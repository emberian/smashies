// SPDX-License-Identifier: AGPL-3.0-only
import SwiftUI
import SmashiesCore
import SmashiesMetal
#if canImport(WebKit)
import WebKit
#endif

@available(iOS 18, macOS 15, *)
@MainActor
final class BrowserSession: NSObject, ObservableObject {
    typealias Reply = @MainActor (Any?, String?) -> Void

    struct Prompt: Identifiable {
        let id = UUID()
        let origin: BrowserOrigin
        let intent: BrowserIntent?
        let reply: Reply
    }

    @Published private(set) var origin: BrowserOrigin?
    @Published private(set) var connections: Set<BrowserOrigin> = []
    @Published private(set) var grant: SessionGrant?
    @Published private(set) var pending: Prompt?
    @Published private(set) var toast: String?
    @Published var address = BrowserOrigin.studio.id
    @Published var problem: String?
    @Published var canGoBack = false
    @Published var canGoForward = false
    weak var store: SmashiesWalletStore?
    weak var flow: WalletFlow?
    #if canImport(WebKit)
    weak var web: WKWebView?
    #endif
    var visible = false
    private var proving = false
    private var clearToast: Task<Void, Never>?

    func bind(_ site: BrowserOrigin, cap: UInt64, duration: TimeInterval, transfers: Bool) {
        guard cap > 0, (60...86400).contains(duration), site == origin || site == .studio else { return }
        grant = SessionGrant(origin: site, expires: Date().addingTimeInterval(duration),
                             allowsTransfers: transfers, remaining: cap)
    }

    func revoke() { grant = nil }

    func reset() {
        cancel()
        revoke()
        connections.removeAll()
        toast = nil
    }

    func disconnect(_ site: BrowserOrigin) {
        connections.remove(site)
        if grant?.origin == site { revoke() }
        if pending?.origin == site { cancel() }
    }

    func cancel() {
        guard let prompt = pending else { return }
        pending = nil
        prompt.reply(nil, "Request cancelled.")
        if case .browserApproval = flow?.drawer, flow?.show == nil { flow?.finish() }
    }

    func connect(_ prompt: Prompt) {
        guard pending?.id == prompt.id, prompt.intent == nil, prompt.origin == origin, visible,
              let store else { cancel(); return }
        pending = nil
        connections.insert(prompt.origin)
        prompt.reply(connection(store), nil)
        flow?.finish()
    }

    private func connection(_ store: SmashiesWalletStore) -> [String: Any] {
        ["connected": true, "merkleAnchor": store.merkleAnchorHex, "supportedAssets": ["wSOL", "USDC"]]
    }

    func approve(_ prompt: Prompt) async throws -> SmashOutcome {
        guard pending?.id == prompt.id, prompt.intent != nil else { throw BrowserError("Approval expired.") }
        pending = nil
        proving = true
        return try await execute(prompt, reservation: nil)
    }

    private func execute(_ prompt: Prompt, reservation: (UUID, UInt64)?) async throws -> SmashOutcome {
        defer { proving = false }
        let automatic = reservation != nil
        do {
            guard let store, let intent = prompt.intent, visible, origin == prompt.origin,
                  connections.contains(prompt.origin) else { throw BrowserError("Session changed. Please reconnect.") }
            if let (id, _) = reservation {
                guard let grant, grant.id == id, grant.expires > .now else { throw BrowserError("Agent Grant expired.") }
            }
            let outcome = try await intent.execute(store)
            let shard = outcome.shard
            var receipt: [String: Any] = [
                "digest": shard.proofDigestHex, "proveMs": shard.proveMs, "verifyMs": shard.verifyMs,
                "proofBytes": SpliffConstants.wireSize, "packets": shard.packetCount,
                "autoApprovedByGrant": automatic, "usedGPU": shard.usedGPU,
            ]
            // Only an explicitly addressed, encrypted delivery can go back to a site.
            if case .stealthDelivery = outcome.dropPayload, let drop = outcome.dropPayload {
                receipt["dropUrl"] = SmashdropCodec.encodeURL(drop).absoluteString
            }
            prompt.reply(receipt, nil)
            if automatic {
                let backend = shard.usedGPU ? "Metal" : "CPU"
                toast = "⚡ Auto-proved on \(backend) · \(Int(shard.proveMs.rounded())) ms · Agent Grant"
                clearToast?.cancel()
                clearToast = Task { [weak self] in
                    do { try await Task.sleep(for: .seconds(3)) } catch { return }
                    self?.toast = nil
                }
            }
            return outcome
        } catch {
            if let (id, cost) = reservation, grant?.id == id { grant?.remaining += cost }
            prompt.reply(nil, "Transaction could not be completed.")
            throw error
        }
    }

    private func receive(_ message: [String: Any], from site: BrowserOrigin, reply: @escaping Reply) throws {
        guard visible, site == origin, let store, let flow, !store.merkleAnchorHex.isEmpty,
              let method = message["method"] as? String else { throw BrowserError("Wallet unavailable.") }
        if method != "connect" && !connections.contains(site) { throw BrowserError("Connect this site first.") }
        switch method {
        case "getBalances":
            reply(["wSOL": TokenAmount.format(store.balance(for: .mintA), decimals: 9),
                   "USDC": TokenAmount.format(store.balance(for: .mintB))], nil)
        case "createStealthAddress":
            reply(["dropUrl": try SmashdropCodec.encodeURL(store.createStealthAddress()).absoluteString], nil)
        case "market" where site == .studio:
            reply(["price": TokenAmount.format(store.markPriceE6), "positions": store.perpPositions.count,
                   "orders": store.orders.filter { !$0.isCancelledOrFilled }.count], nil)
        case "testVenue" where site == .studio:
            guard let encoded = message["value"] as? String, encoded.utf8.count <= 2_800_000,
                  let bytes = Data(base64Encoded: encoded), bytes.count <= 2_097_152,
                  let digest = try? SmshProgram.digest(bytes) else { throw BrowserError("Invalid .smsh program.") }
            reply(["digest": SmashiesCrypto.hexEncode(digest), "bytes": bytes.count], nil)
        case "connect" where connections.contains(site):
            reply(connection(store), nil)
        case "connect", "requestTransaction":
            guard flow.drawer == nil, pending == nil, !proving, store.busyMessage == nil else { throw BrowserError("Wallet busy.") }
            let intent = method == "connect" ? nil : try BrowserIntent(message["value"] as? [String: Any] ?? [:], store: store)
            let prompt = Prompt(origin: site, intent: intent, reply: reply)
            if let intent, var budget = grant,
               let cost = budget.reserve(for: site, asset: intent.asset, amount: intent.amount,
                                         transfer: intent.isTransfer, price: intent.price) {
                // Reserve synchronously so two messages cannot spend the same allowance.
                proving = true
                grant = budget
                Task { _ = try? await self.execute(prompt, reservation: (budget.id, cost)) }
            } else {
                pending = prompt
                flow.drawer = .browserApproval
            }
        default: throw BrowserError("Unsupported wallet request.")
        }
    }
}

#if canImport(WebKit)
@available(iOS 18, macOS 15, *)
extension BrowserSession: WKNavigationDelegate, WKScriptMessageHandlerWithReply, WKURLSchemeHandler {
    private static let bridge = """
    (() => {
      const post = (method, value = null) => window.webkit.messageHandlers.smashies.postMessage({method, value});
      Object.defineProperty(window, 'smashies', {value: Object.freeze({
        isSmashies: true,
        connect: () => post('connect'),
        getBalances: () => post('getBalances'),
        createStealthAddress: () => post('createStealthAddress'),
        requestTransaction: intent => post('requestTransaction', intent),
        market: () => post('market'),
        testVenue: data => post('testVenue', data)
      })});
    })();
    """

    func makeWebView(store: SmashiesWalletStore, flow: WalletFlow) -> WKWebView {
        self.store = store
        self.flow = flow
        let configuration = WKWebViewConfiguration()
        configuration.websiteDataStore = .nonPersistent()
        configuration.setURLSchemeHandler(self, forURLScheme: "smashies")
        let scripts = configuration.userContentController
        scripts.addScriptMessageHandler(self, contentWorld: .page, name: "smashies")
        scripts.addUserScript(WKUserScript(source: Self.bridge, injectionTime: .atDocumentStart, forMainFrameOnly: true))
        let view = WKWebView(frame: .zero, configuration: configuration)
        view.navigationDelegate = self
        view.allowsBackForwardNavigationGestures = true
        web = view
        view.load(URLRequest(url: URL(string: BrowserOrigin.studio.id)!))
        return view
    }

    func userContentController(_ userContentController: WKUserContentController, didReceive message: WKScriptMessage,
                               replyHandler: @escaping @MainActor (Any?, String?) -> Void) {
        let frame = message.frameInfo
        let security = frame.securityOrigin
        guard frame.isMainFrame, let web, message.webView === web, let url = web.url,
              let site = BrowserOrigin(url), site == origin,
              let body = message.body as? [String: Any] else {
            replyHandler(nil, "An active top-level page is required.")
            return
        }
        if site == .studio {
            // A nonstandard scheme can have an opaque security origin. Only the
            // literal main resource served by this scheme handler is Studio.
            guard frame.request.url.flatMap(BrowserOrigin.init) == .studio else {
                replyHandler(nil, "Studio origin mismatch.")
                return
            }
        } else {
            let port = security.port == 0 ? (security.protocol == "https" ? 443 : 80) : security.port
            guard security.protocol == url.scheme?.lowercased(), security.host.lowercased() == url.host?.lowercased(),
                  port == (url.port ?? (url.scheme == "https" ? 443 : 80)) else {
                replyHandler(nil, "Site origin mismatch.")
                return
            }
        }
        do { try receive(body, from: site, reply: replyHandler) }
        catch { replyHandler(nil, (error as? BrowserError)?.message ?? "Invalid wallet request.") }
    }

    func webView(_ webView: WKWebView, start task: WKURLSchemeTask) {
        guard let url = task.request.url, BrowserOrigin(url) == .studio else {
            task.didFailWithError(URLError(.unsupportedURL))
            return
        }
        let html = Data(StudioPage.html.utf8)
        task.didReceive(URLResponse(url: url, mimeType: "text/html", expectedContentLength: html.count,
                                    textEncodingName: "utf-8"))
        task.didReceive(html)
        task.didFinish()
    }

    func webView(_ webView: WKWebView, stop task: WKURLSchemeTask) {}

    func webView(_ webView: WKWebView, decidePolicyFor action: WKNavigationAction,
                 decisionHandler: @escaping @MainActor (WKNavigationActionPolicy) -> Void) {
        if origin == .studio, action.sourceFrame.isMainFrame, action.navigationType == .linkActivated,
           let url = action.request.url, url.absoluteString.hasPrefix(SmashdropCodec.urlPrefix),
           case .stealthDelivery = try? SmashdropCodec.decodeURL(url), visible, flow?.drawer == nil {
            decisionHandler(.cancel)
            flow?.receive(url)
            return
        }
        guard let url = action.request.url, let site = BrowserOrigin(url),
              site != .studio || action.targetFrame?.isMainFrame == true else {
            decisionHandler(.cancel)
            return
        }
        if action.targetFrame == nil {
            decisionHandler(.cancel)
            webView.load(action.request)
        } else { decisionHandler(.allow) }
    }

    func webView(_ webView: WKWebView, decidePolicyFor response: WKNavigationResponse,
                 decisionHandler: @escaping @MainActor (WKNavigationResponsePolicy) -> Void) {
        decisionHandler(response.response.url.flatMap(BrowserOrigin.init) == nil ? .cancel : .allow)
    }

    func webView(_ webView: WKWebView, didStartProvisionalNavigation navigation: WKNavigation!) {
        guard webView === web else { return }
        origin = nil
        problem = nil
        cancel()
    }

    func webView(_ webView: WKWebView, didCommit navigation: WKNavigation!) { reflect(webView) }
    func webView(_ webView: WKWebView, didFinish navigation: WKNavigation!) { reflect(webView) }

    private func reflect(_ view: WKWebView) {
        guard view === web, let url = view.url else { return }
        origin = BrowserOrigin(url)
        address = url.absoluteString
        canGoBack = view.canGoBack
        canGoForward = view.canGoForward
    }

    func webView(_ webView: WKWebView, didFailProvisionalNavigation navigation: WKNavigation!, withError error: Error) {
        if (error as NSError).code != NSURLErrorCancelled { problem = error.localizedDescription }
    }

    func webView(_ webView: WKWebView, didFail navigation: WKNavigation!, withError error: Error) {
        problem = error.localizedDescription
        origin = nil
        cancel()
    }

    func webViewWebContentProcessDidTerminate(_ webView: WKWebView) {
        origin = nil
        cancel()
        problem = "Page closed. Reload to reconnect."
    }
}
#endif
