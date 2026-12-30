# Verify a keeper before delegation

[Keeper leases](KEEPER_AND_VENUES.md#register-and-verify-an-enclave) · [Proof boundary](AUDIT_AND_PROOFS.md#keeper-attestation)

A verified keeper learns the terms in a private opening. Give it only the order policy, salt, opening and commitment. Keep the spending key and full proving witness local. The CLI rehearsal creates plaintext JSON. The browser, Rust and native delegation APIs encrypt that JSON for the authenticated address.

## Request a quote

1. Choose a trusted RPC, an independently verified program ID and the keeper account. Obtain the approved 48-byte image measurement and minimum component versions independently of the keeper. The endpoint must match the exact bytes hashed into the record.
2. Generate a fresh 32-byte challenge for this opening. In the browser choose **Delegate** and copy the hex challenge. Send the decoded bytes to the keeper. The measured program must derive or check its own delivery address, compute the binding and request hardware evidence. Never accept the operator's choice of challenge or trust anchors.
3. Load the response within two minutes. The browser reads the finalized account and checks its program owner. Enter the image and component floors in lowercase hex. Choose **Verify enclave quote**, then **Download encrypted .minismash**. Changing inputs invalidates the result. After a failed verification request a new challenge.
4. Deliver the encrypted file to the registered endpoint. The measured process decrypts it with its own viewing key and diversifier. Verification and download do not submit an order or publish the file.

The browser and native response is a JSON object. Encode binary values in standard base64. Keep the trust policy and account data outside this object.

| Field | Contents |
|---|---|
| `address` | 2,096 canonical DiversifiedStealth bytes |
| `quote` | Raw report, COSE document or QuoteV4, up to 65,536 bytes |
| `certificates` | For SNP, an array of three DER certificates ordered VCEK, ASK, ARK. For Nitro and TDX, an empty array. |

The 224-byte active `SPLFKPR1` record supplies platform, image, address binding and endpoint hash. Clients check the bond, tier and endpoint, recompute `K_BINDING = SHA256(0x3c || LE8(platform) || measurement48 || address2096)` at offset 152 and require the signed report data to equal the resulting 32 bytes followed by the challenge. A digest matching the registry alone provides no freshness.

## Hardware profiles

The three verifiers check X.509 issuer signatures and the signed hardware message separately. SEV-SNP reports and Nitro `COSE_Sign1` documents use ECDSA P-384. TDX v4 quote signatures use ECDSA P-256. On Apple platforms CryptoKit handles ECDSA and Security verifies RSA-PSS on the AMD CA path. These checks run off chain.

Every path terminates at a platform-specific SHA-256 pin over the root's DER SubjectPublicKeyInfo. The clients verify signatures over the original certificate bodies, issuer names, validity at verification time, CA roles, path length, key usage when present and the root self-signature. They reject unsupported critical extensions. The clients never download a certificate from a URL in evidence.

- **AMD SEV-SNP, platform 1.** Use the [Milan](https://kdsintf.amd.com/vcek/v1/Milan/cert_chain) or [Genoa](https://kdsintf.amd.com/vcek/v1/Genoa/cert_chain) KDS path. Supply four minimum levels in boot loader, TEE, SNP, microcode order. Both current and reported TCB must meet them. Match the VCEK component extensions exactly to the reported levels and the hardware ID to the chip ID. [AMD's firmware ABI](https://docs.amd.com/v/u/en-US/56860_PUB_SEV_SNP) allocates 72 little-endian bytes per P-384 scalar. The 48 significant bytes begin at 672 and 744. The signed prefix is 672 bytes. VMPL must be zero, migration and debug disabled. This profile uses VCEK only.
- **AWS Nitro, platform 2.** Use [Root-G1 and the signed document format](https://docs.aws.amazon.com/enclaves/latest/user/verify-root.html). Put the complete 64 bytes in `user_data`. The PCR map must include nonzero 48-byte PCRs 0, 1 and 2. PCR0 must match the approved image. The timestamp is in milliseconds. The browser accepts up to two minutes of age and five seconds of future skew. Use an ES384 protected header, empty unprotected map and definite-length CBOR with unique keys. The signed payload bytes retain their original order. The optional Sign1 tag is accepted. The embedded CA array runs from root to leaf issuer.
- **Intel TDX, platform 3.** Supply 16 minimum TCB bytes in report order. The [DCAP quote format](https://download.01.org/intel-sgx/sgx-dcap/1.20/linux/docs/Intel_TDX_DCAP_Quoting_Library_API.pdf) uses type 6 QE certification data enclosing a type 5 PEM path to the [Intel SGX root](https://certificates.trustedservices.intel.com/Intel_SGX_Provisioning_Certification_RootCA.pem). Check the PCK signature on the QE report, the SHA-256 binding of the attestation key and QE authentication bytes, then the quote signature over 632 bytes. The profile requires a non-debug TD with SEPT_VE_DISABLE set. The pinned [TD_QE identity](https://api.trustedservices.intel.com/tdx/certification/v4/qe/identity) checks the signer, product 2, ISVSVN at least 4, `MISCSELECT` and masked flags. The image policy covers MRTD. Runtime register values are signed but have no independent allowlist.

## Release and evidence

The [Rust verifier](../../crates/smashies-keeper/src/tee.rs) separates offline verification from permission to release. Create `Challenge::new()`, obtain evidence and read the account through `registered_node`. Consume the challenge in `RegisteredNode::verify_quote`. Only the built-in production roots can issue a `VerifiedKeeper`. Use `seal_minismash` for a file or `Bundle::seal_registered` for a scheduled trigger. The latter retains its own AES-GCM-SIV job format.

The [browser](../../web/src/tee-verify.js) and [native wallet](../../ios/Sources/SmashiesCore/TeeQuoteVerifier.swift) produce the same binary file as Rust. In order it contains ASCII `SPLFMIN1`, the 3,088-byte stealth encryption of a random 32-byte secret, a 12-byte random IV, the AES-256-GCM ciphertext of the opening and a 16-byte tag. The binding is associated data. The original opening must fit in 65,536 bytes. Inside the measured process `Runner::with_minismash` authenticates the delivery and passes the decrypted bytes to the trusted callback. The file format is separate from proof-only relays and on-chain settlement.

**[Tested]** [Signed test cases](../../ios/Tests/SmashiesTests/Vectors/tee.json) use isolated test keys for matching registry records and intentional policy failures. [Historical samples](../../ios/Tests/SmashiesTests/Vectors/tee-paths.json) use public certificates and signed messages from [Google's SNP sample](https://github.com/google/go-sev-guest/tree/main/verify/testdata), [Evervault's Nitro sample](https://github.com/evervault/attestation-doc-validation/tree/main/test-data) and [Google's TDX sample](https://github.com/google/go-tdx-guest/tree/main/testing/testdata). They exercise the production pins and signatures at fixed times. They cannot authorize a new job.

**[Assumed]** Trust the clock, registry source, selected measurements, minimum TCB levels, unrevoked issuer keys, hardware isolation and measured program's handling of keys and report data. Hardware certificates use classical signature schemes. They provide no post-quantum security claim.

**[Open]** These offline profiles do not refresh revocation lists, Intel TCB status or QE identity collateral. Review policy and revocations externally before deployment. A valid signature does not establish rollback protection, continuous availability, trusted price inputs or secret erasure. [Lean](../../lean/Smashies/Protocol/TeeAttestation.lean) models binary parsing and [platform-specific refusal checks](AUDIT_AND_PROOFS.md#keeper-attestation) under external authenticators. Client implementation equivalence and live deployment remain separate obligations.
