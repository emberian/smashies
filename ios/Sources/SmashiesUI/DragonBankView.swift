// SPDX-License-Identifier: AGPL-3.0-only
import SwiftUI

enum BankPhase: Equatable {
    case intact
    case charging
    case smashing(Date)
    case rejected(Date)
}

struct DragonBankView: View {
    var glaze: Color = Obsidian.lime
    var collared = false
    var phase: BankPhase = .intact
    var xray = false
    var animated = true
    var stage = true
    @Environment(\.accessibilityReduceMotion) private var reduceMotion
    @State private var tilt = CGSize.zero

    var body: some View {
        TimelineView(
            .animation(
                minimumInterval: phase == .intact ? 1 / 30 : nil,
                paused: !animated || reduceMotion)
        ) { tick in
            Canvas { context, size in
                let scale = min(size.width / 360, size.height / 244)
                context.translateBy(x: size.width / 2, y: size.height / 2)
                context.scaleBy(x: scale, y: scale)
                context.translateBy(x: -180, y: -122)
                let t = animated && !reduceMotion ? tick.date.timeIntervalSinceReferenceDate : 0
                draw(&context, t: t, date: tick.date)
            }
        }
        .rotation3DEffect(.degrees(reduceMotion ? 0 : tilt.width * 0.1), axis: (x: 0, y: 1, z: 0))
        .rotation3DEffect(.degrees(reduceMotion ? 0 : -tilt.height * 0.12), axis: (x: 1, y: 0, z: 0))
        .simultaneousGesture(
            DragGesture(minimumDistance: 6).onChanged { drag in
                tilt = CGSize(
                    width: min(100, max(-100, drag.translation.width)),
                    height: min(60, max(-60, drag.translation.height)))
            }.onEnded { _ in withAnimation(.spring) { tilt = .zero } },
            including: animated && stage && phase == .intact ? .all : .subviews
        )
        .accessibilityHidden(true)
    }

    private func draw(_ context: inout GraphicsContext, t: Double, date: Date) {
        let light = collared ? Obsidian.violet : glaze
        var flight: Double?
        var recoil = 0.0
        switch phase {
        case .smashing(let start): flight = max(0, date.timeIntervalSince(start))
        case .rejected(let start): recoil = max(0, 1 - date.timeIntervalSince(start) * 1.7)
        default: break
        }
        if stage {
            glow(&context, center: .init(x: 180, y: 136), radius: 148, color: light.opacity(0.24))
            let rim = path([24, 158, 186, 89, 336, 151, 174, 232])
            context.stroke(
                rim, with: .color(light.opacity(0.55)),
                style: StrokeStyle(lineWidth: 1, dash: [4, 5]))
            let base = path([46, 158, 186, 98, 314, 152, 174, 221])
            context.fill(base.offsetBy(dx: 0, dy: 5), with: .color(.black))
            context.stroke(base.offsetBy(dx: 0, dy: 5), with: .color(light.opacity(0.38)))
            context.fill(base, with: .color(Obsidian.void.opacity(0.78)))
            context.stroke(base, with: .color(light.opacity(0.72)))
            context.stroke(
                path([72, 174, 108, 192, 129, 202], close: false),
                with: .color(light), lineWidth: 3)
            context.stroke(path([252, 187, 286, 170], close: false), with: .color(light), lineWidth: 3)
            for (x, y) in [(32, 84), (317, 55), (319, 195), (54, 200)] {
                let point = CGPoint(x: x, y: y)
                context.stroke(
                    Path(CGRect(x: point.x - 3, y: point.y, width: 6, height: 0.5)),
                    with: .color(light.opacity(0.7)))
                context.stroke(
                    Path(CGRect(x: point.x, y: point.y - 3, width: 0.5, height: 6)),
                    with: .color(light.opacity(0.7)))
            }
        }
        if let flight, reduceMotion || flight > 1.3 { return }
        let tremor = phase == .charging ? 1.65 : 0
        context.translateBy(
            x: sin(84 * t) * tremor + recoil * sin(54 * t) * 11,
            y: 3.6 * sin(1.8 * t) + tremor * cos(109 * t) - recoil * 6)
        context.translateBy(x: 180, y: 122)
        context.rotate(by: .degrees(1.2 * sin(t) + 6 * recoil))
        context.translateBy(x: -180, y: -122)
        let shine = (t * 67).truncatingRemainder(dividingBy: 450) - 35

        for (index, facet) in Self.mesh.enumerated() {
            var piece = context
            let p = facet.pivot
            let n = Double(index)
            if let s = flight {
                let speed = 1.1 + abs(sin(n * 12.1)) * 2.2
                let vx = (p.x - 180) * speed + 72 * cos(n * 1.7)
                let vy = (p.y - 145) * speed - 114 - 102 * abs(cos(n * 7))
                piece.translateBy(x: p.x + vx * s, y: p.y + vy * s + 355 * s * s)
                piece.rotate(by: .radians(s * 9 * sin(n * 4.2)))
                piece.scaleBy(x: cos(s * (n.truncatingRemainder(dividingBy: 5) + 2)), y: 1)
                piece.translateBy(x: -p.x, y: -p.y)
                piece.opacity = min(1, max(0, (1.28 - s) * 1.55))
            } else if xray {
                piece.opacity = 0.3
            }
            let gleam = max(0, 1 - abs(shine - p.x - p.y * 0.42) / 42)
            let surface = facet.face
            let brightness = facet.tone + 0.17 * gleam
            piece.fill(surface, with: .color(Obsidian.void))
            piece.fill(surface, with: .color(light.opacity(min(brightness, 1))))
            if brightness > 1 {
                piece.fill(surface, with: .color(.white.opacity(min(1, (brightness - 1) * 1.9))))
            }
            piece.stroke(surface, with: .color(light.opacity(0.37)), lineWidth: 0.75)
        }
        if let s = flight {
            burst(&context, elapsed: s, light: light)
            return
        }
        // Recessed spine, snout and luminous iris.
        context.fill(path([167, 78, 209, 63, 223, 69, 180, 85]), with: .color(Obsidian.void))
        context.stroke(path([167, 78, 180, 85, 223, 69], close: false), with: .color(.white.opacity(0.85)))
        for points in [
            [72.0, 142, 78, 145, 78, 154, 72, 151], [87, 149, 93, 152, 93, 161, 87, 158],
            [83, 108, 91, 111, 90, 123, 84, 120], [122, 120, 149, 113, 140, 133, 126, 133],
        ] {
            context.fill(path(points), with: .color(Obsidian.void))
        }
        glow(&context, center: .init(x: 134, y: 125), radius: 18, color: light.opacity(0.66))
        context.fill(path([125, 123, 144, 118, 138, 130, 129, 130]), with: .color(light))
        context.fill(path([134, 120, 136, 125, 133, 132, 132, 125]), with: .color(.black))
        context.fill(path([118, 144, 123, 146, 120, 153]), with: .color(.white))
        if xray {
            for i in 0..<6 {
                let center = CGPoint(x: 196 + (i % 3) * 26, y: 144 - (i / 3) * 25 - (i % 3) * 6)
                coin(&context, center: center, size: 0.67, color: Obsidian.gold)
            }
        }
        if collared { collar(&context, recoil: recoil) }
        if !collared || xray {
            coin(&context, center: .init(x: 194, y: 40 + sin(2.6 * t) * 5), size: 1, color: Obsidian.gold)
        }
        if phase == .charging || recoil > 0 {
            let color = recoil > 0 ? Obsidian.red : Obsidian.lime
            for points in [
                [207.0, 77, 182, 117, 200, 114, 164, 171, 178, 129, 157, 132, 189, 82],
                [192, 122, 229, 134, 224, 146, 254, 158, 249, 146, 279, 129],
                [171, 118, 147, 104, 124, 109, 113, 92, 94, 88],
                [205, 93, 230, 95, 235, 109, 265, 91, 295, 95],
            ] {
                let crack = path(points, close: false)
                context.stroke(crack, with: .color(color.opacity(0.36)), lineWidth: 7)
                context.stroke(crack, with: .color(color), lineWidth: 3)
                context.stroke(crack, with: .color(.white), lineWidth: 1)
            }
            glow(&context, center: .init(x: 181, y: 122), radius: 72, color: color.opacity(0.5))
        }
    }

    private func collar(_ context: inout GraphicsContext, recoil: Double) {
        let steel: GraphicsContext.Shading = .linearGradient(
            Gradient(colors: [.white, .gray, Color(rgb: 0x343249), .white, Color(rgb: 0x424459)]),
            startPoint: .init(x: 160, y: 80), endPoint: .init(x: 200, y: 160))
        let belt = path([144, 91, 202, 61, 231, 71, 175, 104, 197, 155, 176, 184, 157, 177, 171, 152])
        context.fill(belt, with: steel)
        context.stroke(belt, with: .color(.white.opacity(0.85)), lineWidth: 1.5)
        let rune = recoil > 0 ? Obsidian.red : Obsidian.violet
        for i in 0..<5 {
            let x = Double(i * 10 + 159)
            let y = Double(91 - 5 * i)
            let glyph = path([x, y, x + 3, y - 6, x + 8, y - 3, x + 6, y + 3])
            context.fill(glyph, with: .color(Obsidian.void))
            context.stroke(glyph, with: .color(rune), lineWidth: 2)
        }
        glow(&context, center: .init(x: 181, y: 128), radius: 32, color: rune)
        context.stroke(
            Path(roundedRect: CGRect(x: 172, y: 104, width: 18, height: 27), cornerRadius: 9),
            with: steel, lineWidth: 5)
        let lock = path([164, 119, 198, 116, 198, 140, 181, 150, 164, 141])
        context.fill(lock, with: .color(Obsidian.card))
        context.stroke(lock, with: steel, lineWidth: 3)
        context.fill(
            path([181, 123, 187, 129, 183, 133, 185, 140, 177, 140, 179, 133, 175, 129]),
            with: .color(rune))
    }

    private func coin(_ context: inout GraphicsContext, center: CGPoint, size: Double, color: Color) {
        var c = context
        c.translateBy(x: center.x, y: center.y)
        c.scaleBy(x: size, y: size)
        c.rotate(by: .degrees(-21))
        glow(&c, center: .zero, radius: 35, color: color.opacity(0.48))
        let rim = Path(ellipseIn: .init(x: -13, y: -20, width: 26, height: 40))
        c.fill(rim.offsetBy(dx: 5, dy: 1), with: .color(Color(rgb: 0x936026)))
        c.fill(
            rim,
            with: .linearGradient(
                .init(colors: [.white, color, Color(rgb: 0xFFA22D)]),
                startPoint: .init(x: -10, y: -17), endPoint: .init(x: 9, y: 18)))
        c.stroke(rim, with: .color(.white.opacity(0.86)))
        c.stroke(
            Path(ellipseIn: .init(x: -10, y: -16, width: 20, height: 32)),
            with: .color(.black.opacity(0.34)), lineWidth: 1.5)
        c.fill(
            path([1, -11, 6, -11, 0, -1, 6, -1, -5, 12, -1, 2, -6, 2]),
            with: .color(Obsidian.void.opacity(0.72)))
    }

    private func burst(_ context: inout GraphicsContext, elapsed s: Double, light: Color) {
        glow(
            &context, center: .init(x: 184, y: 129), radius: 100 + s * 170,
            color: Obsidian.gold.opacity(max(0, 1 - s * 1.6)))
        for i in 0..<36 {
            let angle = Double(i) * 2.39996
            let speed = 100 + Double(i * 83 % 262)
            let center = CGPoint(
                x: 183 + cos(angle) * speed * s,
                y: 134 + (sin(angle) * speed - 196) * s + 306 * s * s)
            var spark = context
            spark.opacity = min(1, max(0, (1.28 - s) * 2))
            if i % 4 == 0 {
                coin(&spark, center: center, size: 0.36, color: Obsidian.gold)
            } else {
                let color = i % 2 == 0 ? light : Obsidian.gold
                glow(&spark, center: center, radius: 9, color: color)
                spark.fill(
                    Path(ellipseIn: CGRect(x: center.x - 1.5, y: center.y - 1.5, width: 3, height: 3)),
                    with: .color(.white))
            }
        }
    }

    private func glow(_ c: inout GraphicsContext, center: CGPoint, radius: Double, color: Color) {
        c.fill(
            Path(
                ellipseIn: .init(
                    x: center.x - radius, y: center.y - radius,
                    width: radius * 2, height: radius * 2)),
            with: .radialGradient(
                .init(colors: [color, .clear]), center: center,
                startRadius: 0, endRadius: radius))
    }

    private func path(_ coords: [Double], close: Bool = true) -> Path {
        var result = Path()
        for i in stride(from: 0, to: coords.count, by: 2) {
            let p = CGPoint(x: coords[i], y: coords[i + 1])
            if i == 0 { result.move(to: p) } else { result.addLine(to: p) }
        }
        if close { result.closeSubpath() }
        return result
    }

    private struct Facet: Sendable {
        let face: Path
        let pivot: CGPoint
        let tone: Double
    }

    // Triangulate the convex faces once. Each triangle has its own center of mass.
    private static let mesh: [Facet] = {
        var facets: [Facet] = []
        func panel(_ tone: Double, _ xy: Double...) {
            let a = CGPoint(x: xy[0], y: xy[1])
            for i in stride(from: 2, to: xy.count - 2, by: 2) {
                let b = CGPoint(x: xy[i], y: xy[i + 1])
                let c = CGPoint(x: xy[i + 2], y: xy[i + 3])
                var p = Path()
                p.addLines([a, b, c])
                p.closeSubpath()
                facets.append(
                    .init(
                        face: p, pivot: .init(x: (a.x + b.x + c.x) / 3, y: (a.y + b.y + c.y) / 3),
                        tone: tone + (i == 2 ? 0 : 0.07)))
            }
        }
        // Pointed tail, claws and ridge.
        panel(0.34, 264, 119, 304, 128, 321, 108, 302, 153, 263, 151)
        panel(0.65, 302, 153, 321, 108, 325, 137)
        panel(0.85, 309, 112, 328, 83, 332, 118)
        panel(0.42, 328, 83, 338, 103, 332, 118)
        for (x, y) in [(108.0, 163.0), (164, 182), (243, 159)] {
            panel(0.28, x, y, x + 23, y + 3, x + 21, y + 24, x, y + 18)
            panel(0.12, x + 23, y + 3, x + 37, y - 8, x + 35, y + 17, x + 21, y + 24)
            panel(0.8, x, y + 18, x + 7, y + 12, x + 9, y + 21)
            panel(0.68, x + 10, y + 21, x + 16, y + 15, x + 19, y + 23)
        }
        for (x, y) in [(222.0, 61.0), (243, 66), (262, 79)] {
            panel(0.94, x - 12, y + 5, x + 13, y - 27, x + 7, y + 8)
            panel(0.36, x + 13, y - 27, x + 24, y + 14, x + 7, y + 8)
        }
        // Rear flank, glazed back and breast.
        panel(0.22, 143, 100, 263, 68, 292, 104, 285, 151, 252, 174, 178, 195)
        panel(0.13, 179, 194, 211, 151, 285, 151, 252, 174)
        panel(0.36, 179, 194, 161, 110, 211, 151)
        panel(0.54, 161, 110, 260, 70, 211, 151)
        panel(0.4, 285, 151, 211, 151, 292, 104)
        panel(0.82, 117, 80, 202, 50, 260, 66, 168, 106)
        panel(1.04, 117, 80, 202, 50, 148, 84)
        panel(0.67, 168, 106, 260, 66, 292, 104)
        panel(0.45, 99, 81, 168, 106, 179, 194, 106, 170, 75, 129)
        panel(0.24, 111, 163, 144, 138, 179, 194)
        // Folded wing with sharp ribs and a scalloped trailing edge.
        panel(0.89, 192, 119, 236, 84, 307, 69)
        panel(0.55, 192, 119, 307, 69, 272, 104)
        panel(0.33, 192, 119, 272, 104, 255, 119)
        panel(0.18, 272, 104, 307, 69, 291, 122)
        panel(0.66, 192, 119, 266, 105, 283, 141)
        panel(0.28, 192, 119, 283, 141, 249, 134)
        panel(0.46, 192, 119, 249, 134, 257, 160)
        panel(0.21, 192, 119, 257, 160, 211, 151)
        panel(1.12, 192, 119, 236, 84, 249, 82)
        // Far horn, brow, ears and swept near horn.
        panel(0.68, 83, 95, 62, 44, 108, 73, 119, 91)
        panel(1.16, 62, 44, 108, 73, 92, 75)
        panel(0.32, 62, 44, 92, 75, 83, 95)
        panel(0.84, 83, 95, 103, 74, 148, 80, 168, 106)
        panel(0.6, 83, 95, 168, 106, 141, 137, 75, 129)
        panel(0.39, 83, 95, 112, 107, 102, 147, 75, 129)
        panel(0.93, 83, 95, 148, 80, 112, 107)
        panel(1.1, 112, 107, 168, 106, 122, 120)
        panel(0.28, 166, 106, 179, 158, 141, 137)
        panel(0.8, 159, 99, 194, 88, 177, 114, 158, 121)
        panel(0.25, 159, 105, 187, 94, 171, 111)
        panel(0.77, 129, 87, 120, 61, 128, 31, 152, 64, 163, 96)
        panel(1.22, 128, 31, 152, 64, 137, 70)
        panel(0.51, 128, 31, 137, 70, 120, 61)
        panel(0.42, 120, 61, 137, 70, 152, 98, 129, 87)
        // Blocky ceramic muzzle.
        panel(0.53, 63, 134, 90, 120, 127, 136, 100, 149)
        panel(1.12, 63, 134, 90, 120, 100, 149)
        panel(0.82, 63, 134, 100, 149, 100, 173, 63, 156)
        panel(0.29, 100, 149, 127, 136, 127, 159, 100, 173)
        return facets
    }()
}
