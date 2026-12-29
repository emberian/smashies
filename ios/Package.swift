// swift-tools-version: 6.0
// SPDX-License-Identifier: AGPL-3.0-only

import PackageDescription

let package = Package(
    name: "Smashies",
    platforms: [
        .iOS(.v17),
        .macOS(.v14),
    ],
    products: [
        .library(
            name: "SmashiesMetal",
            targets: ["SmashiesMetal"]
        ),
        .library(
            name: "SmashiesCore",
            targets: ["SmashiesCore"]
        ),
        .library(
            name: "SmashiesUI",
            targets: ["SmashiesUI"]
        ),
    ],
    targets: [
        .target(
            name: "SmashiesMetal",
            resources: [
                .copy("Shaders/SmashiesPLS.metal"),
                .process("Resources"),
            ]
        ),
        .target(
            name: "SmashiesCore",
            dependencies: [
                "SmashiesMetal",
            ]
        ),
        .target(
            name: "SmashiesUI",
            dependencies: [
                "SmashiesCore",
                "SmashiesMetal",
            ]
        ),
        .testTarget(
            name: "SmashiesTests",
            dependencies: [
                "SmashiesCore",
                "SmashiesMetal",
                "SmashiesUI",
            ],
            resources: [.process("Vectors")]
        ),
    ]
)
