// SPDX-License-Identifier: AGPL-3.0-only
import SmashiesCore
import SwiftUI
#if canImport(WebKit)
import WebKit

@available(iOS 18, macOS 15, *)
struct DAppBrowserView: View {
    @EnvironmentObject private var browser: BrowserSession
    @EnvironmentObject private var flow: WalletFlow
    @EnvironmentObject private var store: SmashiesWalletStore
    @FocusState private var editing: Bool

    var body: some View {
        VStack(spacing: 8) {
            HStack(spacing: 12) {
                Button("Back", systemImage: "chevron.left") { browser.web?.goBack() }
                    .disabled(!browser.canGoBack)
                Button("Forward", systemImage: "chevron.right") { browser.web?.goForward() }
                    .disabled(!browser.canGoForward)
                TextField("Search or enter URL", text: $browser.address)
                    .inputStyle().focused($editing).onSubmit { navigate(browser.address) }
                    #if os(iOS)
                    .keyboardType(.URL).submitLabel(.go)
                    #endif
                Button("Reload", systemImage: "arrow.clockwise") { browser.web?.reload() }
                Button("Open Studio", systemImage: "house.fill") { navigate(BrowserOrigin.studio.id) }
            }.labelStyle(.iconOnly)
            if let site = browser.origin { permissions(site) }
            if let error = browser.problem {
                Text(error).font(.caption).foregroundStyle(Obsidian.coral)
            }
            PerpLaunch()
            WebSurface(browser: browser, store: store, flow: flow)
                .clipShape(.rect(cornerRadius: 18))
                .overlay(alignment: .top) {
                    if let toast = browser.toast {
                        Text(toast).font(.caption.bold()).padding(12).foregroundStyle(Obsidian.void)
                            .background(Obsidian.lime, in: Capsule()).padding(.top, 10)
                            .allowsHitTesting(false).transition(.move(edge: .top).combined(with: .opacity))
                    }
                }
        }
        .padding(.horizontal, 12).padding(.top, 8)
        .background(Obsidian.void.ignoresSafeArea())
        .animation(.snappy, value: browser.toast)
    }

    private func navigate(_ text: String) {
        editing = false
        guard let url = BrowserOrigin.destination(text) else {
            browser.problem = "Use HTTPS, local loopback or Studio."
            return
        }
        browser.web?.load(URLRequest(url: url))
    }

    private func permissions(_ site: BrowserOrigin) -> some View {
        let connected = browser.connections.contains(site)
        let tls = site.id.hasPrefix("https://")
        return TimelineView(.periodic(from: .now, by: 1)) { tick in
            let granted = browser.grant?.active(for: site, now: tick.date) == true
            HStack {
                Button { flow.drawer = .grant(site) } label: {
                    Label(site.id, systemImage: site == .studio ? "house.fill" : tls ? "lock.fill" : "lock.open")
                        .tagStyle(tls || site == .studio ? Obsidian.mint : Obsidian.gold)
                        .lineLimit(1).truncationMode(.middle)
                }
                Spacer(minLength: 2)
                Button { flow.drawer = .grant(site) } label: {
                    Label(granted ? "Session Allowance" : connected ? "Connected" : "Session Limit",
                          systemImage: granted ? "bolt.fill" : connected ? "link" : "plus")
                        .tagStyle(granted ? Obsidian.violet : connected ? Obsidian.lime : Obsidian.dim)
                }.fixedSize()
            }.buttonStyle(.plain)
        }
    }
}

@available(iOS 18, macOS 15, *)
private struct WebSurface {
    let browser: BrowserSession
    let store: SmashiesWalletStore
    let flow: WalletFlow
}

#if os(iOS)
@available(iOS 18, *)
extension WebSurface: UIViewRepresentable {
    func makeUIView(context: Context) -> WKWebView { browser.makeWebView(store: store, flow: flow) }
    func updateUIView(_ view: WKWebView, context: Context) {}
}
#elseif os(macOS)
@available(macOS 15, *)
extension WebSurface: NSViewRepresentable {
    func makeNSView(context: Context) -> WKWebView { browser.makeWebView(store: store, flow: flow) }
    func updateNSView(_ view: WKWebView, context: Context) {}
}
#endif
#endif

@available(iOS 18, macOS 15, *)
struct BrowserApproval: View {
    @EnvironmentObject private var browser: BrowserSession
    @EnvironmentObject private var flow: WalletFlow

    var body: some View {
        if let prompt = browser.pending {
            let accent = prompt.intent?.asset.glaze ?? Obsidian.lime
            MineralCard(accent: accent) {
                Text(prompt.intent == nil ? "Connect to wallet?" : "Review transaction").font(.title.bold())
                Label(prompt.origin.id, systemImage: "globe").font(.subheadline.monospaced())
                    .fixedSize(horizontal: false, vertical: true).textSelection(.enabled)
                DragonBankView(glaze: accent).frame(height: 142)
                if let intent = prompt.intent {
                    Text("− " + intent.asset.amount(intent.amount))
                        .font(.largeTitle.bold().monospacedDigit()).foregroundStyle(accent)
                        .minimumScaleFactor(0.6).lineLimit(1)
                    Text(intent.detail).font(.headline).fixedSize(horizontal: false, vertical: true)
                    Text("One approval · Local sandbox proof").detailStyle()
                    SmashButton(title: "Smash & Approve", color: accent, hold: true) {
                        try await browser.approve(prompt)
                    }
                } else {
                    Text("Allow this site to read shielded totals, create receiving addresses and request transactions for this session.")
                    if let grant = browser.grant, grant.active(for: prompt.origin) {
                        Text("An Agent Grant can approve up to $\(TokenAmount.format(grant.remaining)) automatically.")
                            .foregroundStyle(Obsidian.violet)
                    }
                    Button("Connect") { browser.connect(prompt) }.buttonStyle(GlazeButton())
                }
                Button("Cancel") { browser.cancel() }.buttonStyle(GlazeButton(color: Obsidian.dim, filled: false))
            }
            .onDisappear { if browser.pending?.id == prompt.id { browser.cancel() } }
        }
    }
}

#if canImport(WebKit)
enum StudioPage {
    static let html = #"""
<!doctype html><html lang="en"><head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; base-uri 'none'; form-action 'none'">
<title>Smashies Studio</title>
<style>
:root{color-scheme:dark;--ink:#0b0d0f;--lime:#bafb60;--mint:#45f0c8;--dim:#a4afb2;--edge:#2b3235}
*{box-sizing:border-box} body{background:var(--ink);margin:0;font:15px -apple-system,system-ui;color:#f8fbfa}
main{max-width:680px;margin:auto;padding:1px 0 28px}
section,header{padding:16px;border:1px solid var(--edge);border-radius:18px;background:#15191b;margin-bottom:10px}
header{background:radial-gradient(ellipse at top right,#32472b,transparent 70%),#141819}
.row{display:flex;align-items:center;gap:10px;justify-content:space-between}
.row>*{min-width:0}h1,h2,p{margin:0}h1{font-size:26px;letter-spacing:-1px}h2{font-size:18px;letter-spacing:-.4px}
small,p,label{color:var(--dim);line-height:1.45;font-size:13px}p{margin-top:8px}
.kicker{font-size:11px;letter-spacing:1.6px;text-transform:uppercase;color:var(--mint);font-weight:700}
button,input,select{font:inherit;border:0;padding:12px;border-radius:12px;min-height:44px;max-width:100%}
button{font-weight:650;background:var(--lime);color:var(--ink);cursor:pointer}button:active{opacity:.72}
label{display:block;flex:1;margin-top:10px}input,select{width:100%;background:var(--ink);margin-top:5px;color:white;font-size:16px}
.wide{width:100%;margin-top:12px}.mint{background:var(--mint)}.ghost{background:#273034;color:#e4f0ee}
#mark{font:650 24px ui-rounded,system-ui;color:var(--mint)}#funds{font-variant-numeric:tabular-nums}
#status{display:block;position:sticky;top:0;padding:10px 12px;margin:0 0 10px;background:#20292a;color:var(--mint);font-size:13px;border-radius:12px;overflow-wrap:anywhere;z-index:1}
#status:empty,[hidden]{display:none!important}summary{cursor:pointer;color:var(--dim)}#venueResult{overflow-wrap:anywhere}
</style></head><body><main>
<header>
<div class="row"><div><div class="kicker">Offline · Sandbox</div><h1>Dark Studio</h1></div><button id="connect">Connect</button></div>
<p id="funds">Connect to see balances and trade with local proofs.</p>
</header>
<output id="status" role="status" aria-live="polite"></output>
<section>
<div class="row"><div><div class="kicker">SOL / USDC</div><h2>Dark Perps Desk</h2></div><span id="mark">—</span></div>
<p id="positions">Local mark · Capped gains</p>
<div class="row"><label>Collateral · USDC<input id="cash" value="10" inputmode="decimal"></label>
<label>Leverage<select id="leverage"><option>2</option><option selected>3</option><option>5</option><option>10</option></select></label></div>
<div class="row"><button id="long" class="wide mint">Open long</button><button class="wide ghost" id="short">Open short</button></div>
</section>
<section><div class="kicker">Spot · Best dark route</div><h2>Quick swap</h2>
<div class="row"><label>Sell<input id="sell" value="5" inputmode="decimal"></label>
<label>Asset<select id="asset"><option>USDC</option><option>wSOL</option></select></label></div>
<button class="wide" id="swap">Swap privately</button></section>
<section><div class="kicker">Batch auction</div><h2>Sealed-bid Dark RFQ</h2>
<p>Lock a private limit order in this sandbox. Cross or cancel in Trade. No external bids are sent.</p>
<div class="row"><label>Sell · wSOL<input id="bid" value="0.1" inputmode="decimal"></label>
<label>Minimum · USDC<input id="floor" value="16" inputmode="decimal"></label></div>
<p>Price band $150 – $180 · 900 slots</p><button class="wide mint" id="order">Seal bid</button>
</section>
<section><h2>Custom .smsh Venue Tester</h2><p>Check the program structure and fingerprint locally. No installation or execution.</p>
<label>Program file<input type="file" id="program" accept=".smsh"></label>
<button class="wide ghost" id="test">Validate program</button><p id="venueResult"></p></section>
<section><h2>Private transfer</h2>
<label>Recipient stealth link<input id="recipient" placeholder="smashies://drop?data=…"></label>
<label>USDC<input id="send" value="1" inputmode="decimal"></label>
<button class="ghost wide" id="address">Use a fresh address of mine</button><button class="wide" id="transfer">Send privately</button>
<a id="delivery" hidden>Open delivery</a>
</section>
<section><details><summary>Test withdrawal lock</summary><p>Browser withdrawals are always blocked.</p>
<button class="ghost wide" id="withdraw">Check restriction</button></details></section>
</main><script>
const wallet=window.smashies, el=id=>document.getElementById(id), val=id=>el(id).value;
let busy=false;
const statusText=message=>{el('status').textContent=message};
async function refresh(){
 const [funds,market]=await Promise.all([wallet.getBalances(),wallet.market()]);
 el('funds').textContent=funds.wSOL+' wSOL  ·  '+funds.USDC+' USDC';
 el('mark').textContent='$'+market.price;
 el('positions').textContent=market.positions+' positions · '+market.orders+' open orders';
 el('connect').textContent='Refresh';
}
function bind(id,action){
 el(id).onclick=async()=>{
   if(busy)return;busy=true;
   try{statusText('Connecting…');await wallet.connect();await refresh();statusText('');await action()}
   catch(error){statusText(error.message||String(error))}
   finally{busy=false}
 };
}
async function trade(intent){
 statusText('Waiting for wallet…');
 const r=await wallet.requestTransaction(intent);
 statusText((r.autoApprovedByGrant?'Agent Grant':'Approved')+' · '+(r.usedGPU?'Metal':'CPU')+' · '+Math.round(r.proveMs)+' ms · '+r.proofBytes+' bytes · '+r.packets+' packets · '+r.digest.slice(0,12)+'…');
 if(r.dropUrl){el('delivery').hidden=false;el('delivery').href=r.dropUrl}
 await refresh();
}
bind('connect',()=>statusText('Connected · Local sandbox'));
for(const side of ['long','short'])bind(side,()=>trade({kind:'perpOpen',asset:'USDC',amount:val('cash'),side,leverage:val('leverage')}));
bind('swap',()=>trade({kind:'swap',asset:val('asset'),amount:val('sell')}));
bind('order',()=>trade({kind:'miniOrder',asset:'wSOL',amount:val('bid'),minOut:val('floor')}));
bind('address',async()=>{el('recipient').value=(await wallet.createStealthAddress()).dropUrl});
bind('transfer',()=>trade({kind:'transfer',asset:'USDC',amount:val('send'),recipientAddress:val('recipient')}));
bind('withdraw',()=>trade({kind:'withdraw',asset:'USDC',amount:'1'}));
bind('test',async()=>{
 const f=el('program').files[0];el('venueResult').textContent='';
 if(!f||f.size>2097152)throw Error('Choose a .smsh file up to 2 MiB.');
 const bytes=new Uint8Array(await f.arrayBuffer());let raw='';
 for(let i=0;i<bytes.length;i+=8192)raw+=String.fromCharCode(...bytes.subarray(i,i+8192));
 const r=await wallet.testVenue(btoa(raw));el('venueResult').textContent='Valid structure · '+r.bytes+' bytes · SHA-256 '+r.digest;
});
</script></body></html>
"""#
}
#endif
