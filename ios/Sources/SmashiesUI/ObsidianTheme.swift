// SPDX-License-Identifier: AGPL-3.0-only
import SmashiesCore
import SwiftUI

public enum Obsidian {
    public static let void = Color(rgb: 0x0B0D0F)
    public static let card = Color(rgb: 0x141719)
    public static let edge = Color(rgb: 0x2B3033)
    public static let dim = Color(rgb: 0xA1AAAF)
    public static let lime = Color(rgb: 0xBAFB60)
    static let mint = Color(rgb: 0x45F0C8)
    static let gold = Color(rgb: 0xFFC857)
    static let coral = Color(rgb: 0xFF947F)
    static let red = Color(rgb: 0xFF6B5B)
    public static let violet = Color(rgb: 0xC084FC)
}

extension Color {
    init(rgb: Int) {
        self.init(
            red: Double(rgb >> 16) / 255, green: Double(rgb >> 8 & 255) / 255,
            blue: Double(rgb & 255) / 255)
    }
}

struct DiamondGrid: View {
    var body: some View {
        Canvas { context, size in
            var mesh = Path()
            for y in stride(from: 0.0, through: size.height + 10, by: 20) {
                for x in stride(from: 0.0, through: size.width + 20, by: 40) {
                    mesh.move(to: CGPoint(x: x - 20, y: y))
                    mesh.addLine(to: CGPoint(x: x, y: y - 10))
                    mesh.addLine(to: CGPoint(x: x + 20, y: y))
                    mesh.addLine(to: CGPoint(x: x, y: y + 10))
                    mesh.closeSubpath()
                }
            }
            context.stroke(mesh, with: .color(Obsidian.lime.opacity(0.10)), lineWidth: 0.65)
        }
        .allowsHitTesting(false)
        .accessibilityHidden(true)
    }
}

struct Desk<Content: View>: View {
    @ViewBuilder var content: () -> Content
    var body: some View {
        ScrollView {
            VStack(alignment: .leading, spacing: 18, content: content)
                .frame(maxWidth: 640)
                .padding(.horizontal, 16).padding(.vertical, 12)
                .frame(maxWidth: .infinity)
        }
        .scrollDismissesKeyboard(.interactively)
        .background(Obsidian.void.ignoresSafeArea())
    }
}

struct MineralCard<Content: View>: View {
    var accent: Color = .clear
    @ViewBuilder var content: () -> Content

    var body: some View {
        VStack(alignment: .leading, spacing: 13, content: content)
            .frame(maxWidth: .infinity, alignment: .leading)
            .padding(16)
            .background(
                LinearGradient(
                    colors: [accent.opacity(0.075), .clear],
                    startPoint: .topLeading, endPoint: .bottomTrailing)
            )
            .background(Obsidian.card)
            .clipShape(.rect(cornerRadius: 19))
            .overlay(RoundedRectangle(cornerRadius: 19).strokeBorder(Obsidian.edge, lineWidth: 1))
    }
}

struct GlazeButton: ButtonStyle {
    var color: Color = Obsidian.lime
    var filled = true
    @Environment(\.isEnabled) private var enabled

    func makeBody(configuration: Configuration) -> some View {
        configuration.label
            .font(.subheadline.bold()).multilineTextAlignment(.center)
            .padding(.horizontal, 8).padding(.vertical, 10)
            .frame(maxWidth: .infinity, minHeight: 46)
            .foregroundStyle(filled ? Obsidian.void : color)
            .background(filled ? color : color.opacity(0.09), in: .rect(cornerRadius: 13))
            .overlay(RoundedRectangle(cornerRadius: 13).strokeBorder(color.opacity(0.26)))
            .scaleEffect(configuration.isPressed ? 0.97 : 1)
            .opacity(enabled ? (configuration.isPressed ? 0.8 : 1) : 0.43)
            .animation(.snappy(duration: 0.16), value: configuration.isPressed)
    }
}

extension View {
    func tagStyle(_ color: Color = Obsidian.lime) -> some View {
        font(.caption2.monospaced().weight(.semibold))
            .foregroundStyle(color)
            .padding(.horizontal, 8).padding(.vertical, 5)
            .background(color.opacity(0.09), in: .rect(cornerRadius: 7))
            .overlay(RoundedRectangle(cornerRadius: 7).strokeBorder(color.opacity(0.18)))
    }

    func detailStyle() -> some View {
        font(.caption).foregroundStyle(Obsidian.dim).fixedSize(horizontal: false, vertical: true)
    }

    func inputStyle() -> some View {
        textFieldStyle(.plain).font(.body.monospacedDigit()).padding(.horizontal, 12)
            .padding(.vertical, 10).frame(minHeight: 46)
            .background(Obsidian.void, in: .rect(cornerRadius: 12))
            .overlay(RoundedRectangle(cornerRadius: 12).strokeBorder(Obsidian.edge))
            .autocorrectionDisabled()
            #if os(iOS)
        .textInputAutocapitalization(.never)
            #endif
    }
}

struct Field: View {
    let title: String
    @Binding var text: String
    var numeric = true
    var hint = ""
    var maxText: String?
    @Environment(\.isEnabled) private var enabled
    @FocusState private var editing: Bool

    var body: some View {
        VStack(alignment: .leading, spacing: 6) {
            Text(title).font(.caption.weight(.medium)).foregroundStyle(Obsidian.dim)
            HStack {
                TextField(hint.isEmpty ? (numeric ? "0" : title) : hint, text: $text, axis: .vertical)
                    .lineLimit(1...3).accessibilityLabel(title)
                    .focused($editing)
                    .onChange(of: enabled) { _, active in
                        if !active { editing = false }
                    }
                    #if os(iOS)
                    .keyboardType(numeric ? .decimalPad : .default)
                    .toolbar {
                        if editing {
                            ToolbarItemGroup(placement: .keyboard) {
                                Spacer()
                                Button("Hide keyboard", systemImage: "keyboard.chevron.compact.down") {
                                    editing = false
                                }
                            }
                        }
                    }
                    #endif
                if let maxText {
                    Button("MAX") { text = maxText }.font(.caption.bold()).buttonStyle(.plain)
                        .foregroundStyle(Obsidian.lime)
                }
            }.inputStyle()
        }
    }
}

struct Reading: View {
    let name: String
    let value: String
    var color: Color = .white

    init(_ name: String, _ value: String, color: Color = .white) {
        self.name = name
        self.value = value
        self.color = color
    }

    var body: some View {
        LabeledContent {
            Text(value).font(.subheadline.monospaced()).foregroundStyle(color)
                .multilineTextAlignment(.trailing).textSelection(.enabled)
        } label: {
            Text(name).font(.subheadline).foregroundStyle(Obsidian.dim)
        }
    }
}

struct HexReading: View {
    let label: String
    let hex: String

    var body: some View {
        VStack(alignment: .leading, spacing: 5) {
            Text(label).font(.caption.weight(.medium)).foregroundStyle(Obsidian.dim)
            Text(verbatim: String(hex.prefix(32)) + "\n" + String(hex.dropFirst(32)))
                .font(.caption.monospaced()).lineLimit(2).minimumScaleFactor(0.62)
                .textSelection(.enabled).accessibilityLabel(hex)
        }
    }
}

// Token entry never passes through a floating-point representation.
enum TokenAmount {
    static func parse(_ input: String, decimals: Int = 6) -> UInt64? {
        let normalized = input.trimmingCharacters(in: .whitespacesAndNewlines)
            .replacingOccurrences(of: Locale.current.decimalSeparator ?? ".", with: ".")
        let pieces = normalized.split(separator: ".", omittingEmptySubsequences: false)
        guard pieces.count <= 2, let whole = pieces.first,
            pieces.allSatisfy({ $0.utf8.allSatisfy { (48...57).contains($0) } })
        else { return nil }
        let fraction = pieces.count == 2 ? String(pieces[1]) : ""
        guard fraction.count <= decimals, !whole.isEmpty || !fraction.isEmpty else { return nil }
        return UInt64(String(whole) + fraction + String(repeating: "0", count: decimals - fraction.count))
    }

    static func format(_ units: UInt64, decimals: Int = 6) -> String {
        let digits = String(units)
        let padded = String(repeating: "0", count: max(0, decimals + 1 - digits.count)) + digits
        var fraction = padded.suffix(decimals)
        while fraction.last == "0" { fraction.removeLast() }
        return String(padded.dropLast(decimals)) + (fraction.isEmpty ? "" : "." + fraction)
    }
}
