// SPDX-License-Identifier: AGPL-3.0-only
//! One bounded request per connection. Deploy behind a trusted gateway.
use crate::{
    hex, pir,
    pir_server::{Epoch, Tachyon, QUERY_BYTES},
    require, sha, unhex, word, Relay, Result,
};
use std::{
    collections::BTreeMap,
    io::{BufRead, BufReader, Read, Write},
    net::TcpListener,
    time::Duration,
};

const HEADER_LIMIT: u64 = 8192;
const BODY_LIMIT: usize = 96 * 1024;
const JSON: &str = "application/json";
const BINARY: &str = "application/octet-stream";

#[derive(Default)]
pub struct Router {
    pub epochs: BTreeMap<u64, Epoch>,
    pub index: Option<Tachyon>,
    pub pages: BTreeMap<(u64, u32), Epoch>,
}

struct Response(u16, &'static str, Vec<u8>);
impl Response {
    fn error(status: u16) -> Self {
        Self(status, JSON, br#"{"error":true}"#.to_vec())
    }
}
impl Router {
    fn route(
        &self,
        method: &str,
        path: &str,
        body: &[u8],
        receive: &mut impl FnMut(&Relay) -> Result<()>,
    ) -> Result<Response> {
        match (method, path) {
            ("GET", "/health") => Ok(Response(200, JSON, br#"{"ok":true}"#.to_vec())),
            ("GET", p) if p.starts_with("/epoch/") => {
                let id = p[7..].parse::<u64>()?;
                Ok(match self.epochs.get(&id) {
                    Some(e) => Response(200, BINARY, e.bytes().to_vec()),
                    None => Response::error(404),
                })
            }
            ("GET", p) if p.starts_with("/tachyon-gap/") => {
                let nf = unhex(&p[13..])?
                    .try_into()
                    .map_err(|_| "invalid nullifier")?;
                let Some(index) = &self.index else {
                    return Ok(Response::error(404));
                };
                Ok(match index.prove_gap(&nf) {
                    Some(proof) => {
                        Response(200, JSON, serde_json::to_vec(&proof.json(&index.root()))?)
                    }
                    None => Response::error(409),
                })
            }
            ("OPTIONS", "/pir/epoch" | "/pir/query") => Ok(Response(200, BINARY, vec![])),
            ("POST", "/pir/epoch" | "/pir/query") => {
                let key = pir::page(body)?;
                let Some(epoch) = self
                    .pages
                    .get(&key)
                    .or_else(|| self.epochs.get(&key.0).filter(|_| key.1 == 0))
                else {
                    return Ok(Response::error(404));
                };
                let reply = if path == "/pir/epoch" {
                    pir::handle_pir_epoch(epoch, body)?
                } else {
                    pir::handle_pir_query(epoch, body)?
                };
                Ok(Response(200, BINARY, reply))
            }
            ("POST", "/pir-query") => {
                require(body.len() == 8 + QUERY_BYTES, "invalid query length")?;
                let Some(epoch) = self.epochs.get(&word(body, 0)) else {
                    return Ok(Response::error(404));
                };
                Ok(Response(200, BINARY, epoch.respond(&body[8..])?))
            }
            ("POST", "/relay") => {
                let relay = Relay::parse(body)?;
                if receive(&relay).is_err() {
                    return Ok(Response::error(503));
                }
                let id = hex(&sha(&[relay.statement(), relay.proof()]));
                Ok(Response(
                    202,
                    JSON,
                    serde_json::to_vec(&serde_json::json!({"id":id}))?,
                ))
            }
            _ => Ok(Response::error(404)),
        }
    }
    fn read_request(
        &self,
        input: impl Read,
        receive: &mut impl FnMut(&Relay) -> Result<()>,
    ) -> Result<(Response, bool)> {
        let mut reader = BufReader::new(input);
        let mut header = Vec::new();
        let mut limited = (&mut reader).take(HEADER_LIMIT);
        while !header.ends_with(b"\r\n\r\n") {
            require(
                limited.read_until(b'\n', &mut header)? > 0,
                "truncated or oversized headers",
            )?;
        }
        let mut lines = std::str::from_utf8(&header)?.split("\r\n");
        let mut request = lines.next().ok_or("missing request")?.split(' ');
        let method = request.next().ok_or("missing method")?;
        let path = request.next().ok_or("missing path")?;
        require(
            matches!(request.next(), Some("HTTP/1.1" | "HTTP/1.0")) && request.next().is_none(),
            "bad request line",
        )?;
        let mut length = None;
        for line in lines.take_while(|s| !s.is_empty()) {
            let (name, value) = line.split_once(':').ok_or("malformed header")?;
            require(
                !name.is_empty()
                    && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
                    && !name.eq_ignore_ascii_case("transfer-encoding"),
                "unsupported header",
            )?;
            if name.eq_ignore_ascii_case("content-length") {
                require(
                    length.is_none() && value.trim().bytes().all(|b| b.is_ascii_digit()),
                    "invalid content length",
                )?;
                length = Some(value.trim().parse::<usize>()?);
            }
        }
        let size = length.unwrap_or(0);
        if size > BODY_LIMIT && !(path == "/pir/query" && size == pir::STATELESS_QUERY) {
            return Ok((Response::error(413), false));
        }
        require(method == "POST" || size == 0, "unexpected body")?;
        let mut body = vec![0; size];
        reader.read_exact(&mut body)?;
        let pir = matches!(path, "/pir/epoch" | "/pir/query");
        Ok((self.route(method, path, &body, receive)?, pir))
    }
    pub fn handle(
        &self,
        input: impl Read,
        mut output: impl Write,
        mut receive: impl FnMut(&Relay) -> Result<()>,
    ) -> Result<()> {
        let (Response(status, mime, body), pir) = self
            .read_request(input, &mut receive)
            .unwrap_or_else(|_| (Response::error(400), false));
        let text = match status {
            200 => "OK",
            202 => "Accepted",
            400 => "Bad Request",
            404 => "Not Found",
            409 => "Conflict",
            413 => "Content Too Large",
            _ => "Service Unavailable",
        };
        let cors = if pir {
            "Access-Control-Allow-Origin: *\r\nAccess-Control-Allow-Methods: POST\r\nAccess-Control-Allow-Headers: content-type\r\n"
        } else {
            ""
        };
        write!(output,"HTTP/1.1 {status} {text}\r\n{cors}Content-Length: {}\r\nContent-Type: {mime}\r\nCache-Control: no-store\r\nConnection: close\r\n\r\n",body.len())?;
        output.write_all(&body)?;
        Ok(())
    }
    pub fn serve(
        &self,
        listener: TcpListener,
        mut receive: impl FnMut(&Relay) -> Result<()>,
    ) -> Result<()> {
        for stream in listener.incoming() {
            let Ok(stream) = stream else { continue };
            let timeout = Some(Duration::from_secs(10));
            stream.set_read_timeout(timeout)?;
            stream.set_write_timeout(timeout)?;
            if self.handle(&stream, &stream, &mut receive).is_err() {
                eprintln!("connection closed before reply");
            }
        }
        Ok(())
    }
}
