// SPDX-License-Identifier: AGPL-3.0-only
// Biometric Secure Enclave Vault: wraps the 32-byte post-quantum Smashies master seed
// under CryptoKit SecureEnclave.P256 ECIES (`kSecAccessControlBiometryCurrentSet` /
// `.privateKeyUsage`), with a deterministic software P-256 ECIES backend for Simulator
// and headless test environments using the identical wire format.

import CryptoKit
import Foundation
import SmashiesMetal
#if canImport(Security)
import Security
#endif

public enum SecureEnclaveVaultError: Error, LocalizedError, Sendable {
    case invalidSeedLength
    case invalidVaultIdLength
    case accessControlCreationFailed(String)
    case hardwareKeyCreationFailed(String)
    case invalidSealedBox
    case authenticationFailed

    public var errorDescription: String? {
        switch self {
        case .invalidSeedLength: return "Master seed must be exactly 32 bytes"
        case .invalidVaultIdLength: return "Vault ID must be exactly 32 bytes"
        case .accessControlCreationFailed(let msg): return "SecAccessControl error: \(msg)"
        case .hardwareKeyCreationFailed(let msg): return "Secure Enclave key creation error: \(msg)"
        case .invalidSealedBox: return "Malformed Secure Enclave sealed seed box"
        case .authenticationFailed: return "Failed to unseal master seed (wrong key, AAD, or tampered ciphertext)"
        }
    }
}

public enum EnclaveBackendKind: String, Sendable, Codable {
    case hardwareSecureEnclave
    case softwareP256Fallback
}

/// Encrypted envelope wrapping the 32-byte post-quantum Smashies master seed.
/// Plaintext root keys never persist on disk.
public struct SealedSeedBox: Sendable, Equatable, Codable {
    public static let domainString = "smashies/se-vault/v1"

    public let version: UInt8
    public let backend: EnclaveBackendKind
    public let ephemeralPublicKeyX963: Data // 65 bytes uncompressed P-256
    public let nonce12: Data                // 12-byte AES-GCM nonce
    public let ciphertext32: Data           // 32-byte encrypted master seed
    public let tag16: Data                  // 16-byte AES-GCM authentication tag

    public init(
        version: UInt8 = 1,
        backend: EnclaveBackendKind,
        ephemeralPublicKeyX963: Data,
        nonce12: Data,
        ciphertext32: Data,
        tag16: Data
    ) {
        self.version = version
        self.backend = backend
        self.ephemeralPublicKeyX963 = ephemeralPublicKeyX963
        self.nonce12 = nonce12
        self.ciphertext32 = ciphertext32
        self.tag16 = tag16
    }

    /// Compact 127-byte binary serialization suitable for Keychain / iCloud Keychain item data.
    public func encode() -> Data {
        var out = Data(capacity: 127)
        out.append(version)
        out.append(backend == .hardwareSecureEnclave ? 1 : 0)
        out.append(ephemeralPublicKeyX963)
        out.append(nonce12)
        out.append(ciphertext32)
        out.append(tag16)
        return out
    }

    public static func decode(_ data: Data) throws -> SealedSeedBox {
        guard data.count == 127, data[data.startIndex] == 1 else {
            throw SecureEnclaveVaultError.invalidSealedBox
        }
        let backend: EnclaveBackendKind = data[data.startIndex + 1] == 1
            ? .hardwareSecureEnclave
            : .softwareP256Fallback
        return SealedSeedBox(
            version: 1,
            backend: backend,
            ephemeralPublicKeyX963: data.subdata(in: 2..<67),
            nonce12: data.subdata(in: 67..<79),
            ciphertext32: data.subdata(in: 79..<111),
            tag16: data.subdata(in: 111..<127)
        )
    }
}

public protocol EnclaveKeyAgreementBackend: Sendable {
    var kind: EnclaveBackendKind { get }
    var recipientPublicKeyX963: Data { get }
    func sharedSecret(with ephemeralPublicKey: P256.KeyAgreement.PublicKey) throws -> SharedSecret
}

/// Hardware Apple Secure Enclave P-256 key gated by `kSecAccessControlBiometryCurrentSet`
/// and `.privateKeyUsage`.
public final class HardwareSecureEnclaveBackend: EnclaveKeyAgreementBackend, @unchecked Sendable {
    public let kind: EnclaveBackendKind = .hardwareSecureEnclave
    private let privateKey: SecureEnclave.P256.KeyAgreement.PrivateKey

    public var recipientPublicKeyX963: Data {
        privateKey.publicKey.x963Representation
    }

    public var dataRepresentation: Data {
        privateKey.dataRepresentation
    }

    public init(requireBiometryCurrentSet: Bool = true) throws {
        guard SecureEnclave.isAvailable else {
            throw SecureEnclaveVaultError.hardwareKeyCreationFailed("Secure Enclave hardware unavailable")
        }
        #if canImport(Security)
        var flags: SecAccessControlCreateFlags = [.privateKeyUsage]
        if requireBiometryCurrentSet {
            flags.insert(.biometryCurrentSet)
        }
        var cfError: Unmanaged<CFError>?
        guard let accessControl = SecAccessControlCreateWithFlags(
            kCFAllocatorDefault,
            kSecAttrAccessibleWhenUnlockedThisDeviceOnly,
            flags,
            &cfError
        ) else {
            let desc = cfError?.takeRetainedValue().localizedDescription ?? "unknown"
            throw SecureEnclaveVaultError.accessControlCreationFailed(desc)
        }
        do {
            self.privateKey = try SecureEnclave.P256.KeyAgreement.PrivateKey(accessControl: accessControl)
        } catch {
            throw SecureEnclaveVaultError.hardwareKeyCreationFailed(error.localizedDescription)
        }
        #else
        throw SecureEnclaveVaultError.hardwareKeyCreationFailed("Security framework unavailable")
        #endif
    }

    public init(dataRepresentation: Data) throws {
        do {
            self.privateKey = try SecureEnclave.P256.KeyAgreement.PrivateKey(
                dataRepresentation: dataRepresentation
            )
        } catch {
            throw SecureEnclaveVaultError.hardwareKeyCreationFailed(error.localizedDescription)
        }
    }

    public func sharedSecret(with ephemeralPublicKey: P256.KeyAgreement.PublicKey) throws -> SharedSecret {
        try privateKey.sharedSecretFromKeyAgreement(with: ephemeralPublicKey)
    }
}

/// Deterministic or random software P-256 ECIES backend for iOS Simulator and unit tests.
/// Uses the exact same P-256 ECDH + HKDF-SHA256 + AES-GCM-256 protocol as the hardware Secure Enclave.
public final class SoftwareEnclaveBackend: EnclaveKeyAgreementBackend, @unchecked Sendable {
    public let kind: EnclaveBackendKind = .softwareP256Fallback
    private let privateKey: P256.KeyAgreement.PrivateKey
    fileprivate var deviceKey: Data { privateKey.rawRepresentation }

    public var recipientPublicKeyX963: Data {
        privateKey.publicKey.x963Representation
    }

    public init() {
        self.privateKey = P256.KeyAgreement.PrivateKey()
    }

    public init(rawPrivateKey32: Data) throws {
        self.privateKey = try P256.KeyAgreement.PrivateKey(rawRepresentation: rawPrivateKey32)
    }

    public func sharedSecret(with ephemeralPublicKey: P256.KeyAgreement.PublicKey) throws -> SharedSecret {
        try privateKey.sharedSecretFromKeyAgreement(with: ephemeralPublicKey)
    }
}

/// Biometric Secure Enclave Vault for wrapping Smashies root keys and minting isolated
/// withdrawal-disabled `COV1` agent covenants without ever exposing root spend authority.
public final class SecureEnclaveVault: Sendable {
    public let backend: any EnclaveKeyAgreementBackend

    public init(backend: any EnclaveKeyAgreementBackend) {
        self.backend = backend
    }

    /// Creates a hardware Secure Enclave vault when available and entitled, otherwise falls
    /// back gracefully to `SoftwareEnclaveBackend` (Simulator / CLI).
    public static func makeDefault(preferHardwareEnclave: Bool = true) -> SecureEnclaveVault {
        if preferHardwareEnclave, SecureEnclave.isAvailable {
            if let hw = try? HardwareSecureEnclaveBackend(requireBiometryCurrentSet: true) {
                return SecureEnclaveVault(backend: hw)
            }
        }
        return SecureEnclaveVault(backend: SoftwareEnclaveBackend())
    }

    private static func deriveAEADKey(
        sharedSecret: SharedSecret,
        ephemeralPubX963: Data,
        recipientPubX963: Data
    ) -> SymmetricKey {
        let salt = Data(SealedSeedBox.domainString.utf8)
        var info = Data(capacity: ephemeralPubX963.count + recipientPubX963.count)
        info.append(ephemeralPubX963)
        info.append(recipientPubX963)
        return sharedSecret.hkdfDerivedSymmetricKey(
            using: SHA256.self,
            salt: salt,
            sharedInfo: info,
            outputByteCount: 32
        )
    }

    private static func associatedData(vaultId32: Data) -> Data {
        var aad = Data(SealedSeedBox.domainString.utf8)
        aad.append(vaultId32)
        return aad
    }

    private static func zeroize(_ data: inout Data) {
        data.withUnsafeMutableBytes { buf in
            if let base = buf.baseAddress {
                memset(base, 0, buf.count)
            }
        }
    }

    /// Wraps a 32-byte post-quantum Smashies master seed under ECIES to the enclave public key.
    public func sealMasterSeed(_ masterSeed32: Data, vaultId32: Data) throws -> SealedSeedBox {
        guard masterSeed32.count == 32 else { throw SecureEnclaveVaultError.invalidSeedLength }
        guard vaultId32.count == 32 else { throw SecureEnclaveVaultError.invalidVaultIdLength }

        let recipientPub = try P256.KeyAgreement.PublicKey(x963Representation: backend.recipientPublicKeyX963)
        let ephemeralPriv = P256.KeyAgreement.PrivateKey()
        let ephemeralPubX963 = ephemeralPriv.publicKey.x963Representation

        let shared = try ephemeralPriv.sharedSecretFromKeyAgreement(with: recipientPub)
        let symKey = SecureEnclaveVault.deriveAEADKey(
            sharedSecret: shared,
            ephemeralPubX963: ephemeralPubX963,
            recipientPubX963: backend.recipientPublicKeyX963
        )
        let nonce = AES.GCM.Nonce()
        let aad = SecureEnclaveVault.associatedData(vaultId32: vaultId32)
        let sealed = try AES.GCM.seal(masterSeed32, using: symKey, nonce: nonce, authenticating: aad)
        return SealedSeedBox(
            backend: backend.kind,
            ephemeralPublicKeyX963: ephemeralPubX963,
            nonce12: Data(nonce),
            ciphertext32: sealed.ciphertext,
            tag16: sealed.tag
        )
    }

    /// Unseals the 32-byte master seed into a scoped closure and immediately zeroizes the copy.
    public func withUnsealedMasterSeed<T>(
        _ box: SealedSeedBox,
        vaultId32: Data,
        _ body: (Data) throws -> T
    ) throws -> T {
        guard vaultId32.count == 32 else { throw SecureEnclaveVaultError.invalidVaultIdLength }
        guard box.ephemeralPublicKeyX963.count == 65,
              box.nonce12.count == 12,
              box.ciphertext32.count == 32,
              box.tag16.count == 16 else {
            throw SecureEnclaveVaultError.invalidSealedBox
        }

        let ephemeralPub = try P256.KeyAgreement.PublicKey(x963Representation: box.ephemeralPublicKeyX963)
        let shared = try backend.sharedSecret(with: ephemeralPub)
        let symKey = SecureEnclaveVault.deriveAEADKey(
            sharedSecret: shared,
            ephemeralPubX963: box.ephemeralPublicKeyX963,
            recipientPubX963: backend.recipientPublicKeyX963
        )
        let nonce = try AES.GCM.Nonce(data: box.nonce12)
        let sealedBox = try AES.GCM.SealedBox(nonce: nonce, ciphertext: box.ciphertext32, tag: box.tag16)
        let aad = SecureEnclaveVault.associatedData(vaultId32: vaultId32)

        var plaintext: Data
        do {
            plaintext = try AES.GCM.open(sealedBox, using: symKey, authenticating: aad)
        } catch {
            throw SecureEnclaveVaultError.authenticationFailed
        }
        defer { SecureEnclaveVault.zeroize(&plaintext) }
        return try body(plaintext)
    }

    /// Derives the rank-2 `DiversifiedStealth.ViewingKey` without leaking the master seed.
    public func deriveViewingKey(from box: SealedSeedBox, vaultId32: Data) throws -> DiversifiedStealth.ViewingKey {
        try withUnsealedMasterSeed(box, vaultId32: vaultId32) { seed in
            let viewSeed = SmashiesCrypto.sha256Tagged(SpliffConstants.tagStealth, seed, Data("view".utf8))
            return DiversifiedStealth.masterKey(seed32: viewSeed)
        }
    }

    /// Derives the root owner public key `H(0x21 || masterSeed)` without leaving `masterSeed` resident.
    public func deriveRootOwnerPk(from box: SealedSeedBox, vaultId32: Data) throws -> Data {
        try withUnsealedMasterSeed(box, vaultId32: vaultId32) { seed in
            SmashiesCrypto.ownerPk(seed)
        }
    }

    /// Mints an isolated, withdrawal-disabled `COV1` agent covenant grant.
    /// Uses a domain-separated delegated agent subkey derived from `(masterSeed, agentIndex)` so:
    ///   1. The root master seed is NEVER exposed to the offline agent.
    ///   2. `ACT_SHIELD_WITHDRAW` (action 3) is permanently blocked at both the minter and covenant spec layers.
    public func mintAgentCovenant(
        from box: SealedSeedBox,
        vaultId32: Data,
        agentIndex: UInt32,
        maxSpendValue: UInt64,
        minSlot: UInt64,
        maxSlot: UInt64,
        requestedActionMask: UInt32,
        maxConfBps: UInt32,
        regimeLut: Data,
        covSalt: Data
    ) throws -> DelegatedAgentGrant {
        try withUnsealedMasterSeed(box, vaultId32: vaultId32) { seed in
            var agentKey = SmashiesCrypto.sha256Tagged(
                SpliffConstants.tagCovenant,
                seed,
                Data("agent-subkey".utf8),
                SmashiesCrypto.le32(agentIndex)
            )
            defer { SecureEnclaveVault.zeroize(&agentKey) }
            return try OfflineAgentMinter.mintWithdrawalDisabledGrant(
                delegatedSecretKey32: agentKey,
                maxSpendValue: maxSpendValue,
                minSlot: minSlot,
                maxSlot: maxSlot,
                requestedActionMask: requestedActionMask,
                maxConfBps: maxConfBps,
                regimeLut: regimeLut,
                covSalt: covSalt
            )
        }
    }
}

/// Each signed target has its own device-only Keychain identity. A missing
/// entitlement or a locked Keychain must never silently replace an existing key.
public struct DropIdentity: Sendable {
    public let vault: SecureEnclaveVault
    public let box: SealedSeedBox
    public static let id = SmashiesCrypto.sha256(Data("smashies/drop/v1".utf8))

    public static func load(using initial: SecureEnclaveVault) throws -> DropIdentity {
        let query: [String:Any] = [
            kSecClass as String: kSecClassGenericPassword,
            kSecAttrService as String: "town.lunar.smashies.drop.identity",
            kSecAttrAccount as String: "v1",
        ]
        var lookup = query
        lookup[kSecReturnData as String] = true
        var item: CFTypeRef?
        let status = SecItemCopyMatching(lookup as CFDictionary, &item)
        if status == errSecSuccess {
            guard let data = item as? Data, data.count > 127 else { throw SecureEnclaveVaultError.invalidSealedBox }
            let box = try SealedSeedBox.decode(data.prefix(127))
            let key = Data(data.dropFirst(127))
            let backend: any EnclaveKeyAgreementBackend
            switch box.backend {
            case .hardwareSecureEnclave: backend = try HardwareSecureEnclaveBackend(dataRepresentation: key)
            case .softwareP256Fallback: backend = try SoftwareEnclaveBackend(rawPrivateKey32: key)
            }
            return DropIdentity(vault: SecureEnclaveVault(backend: backend),box: box)
        }
        guard status == errSecItemNotFound else { throw NSError(domain: NSOSStatusErrorDomain,code: Int(status)) }
        let key: Data
        if let hw = initial.backend as? HardwareSecureEnclaveBackend { key = hw.dataRepresentation }
        else if let sw = initial.backend as? SoftwareEnclaveBackend { key = sw.deviceKey }
        else { throw SecureEnclaveVaultError.invalidSealedBox }
        var seed = SymmetricKey(size: .bits256).withUnsafeBytes { Data($0) }
        defer { seed.resetBytes(in: 0..<seed.count) }
        let box = try initial.sealMasterSeed(seed,vaultId32: id)
        var record = query
        record[kSecAttrAccessible as String] = kSecAttrAccessibleWhenUnlockedThisDeviceOnly
        record[kSecValueData as String] = box.encode() + key
        let added = SecItemAdd(record as CFDictionary,nil)
        guard added == errSecSuccess else { throw NSError(domain: NSOSStatusErrorDomain,code: Int(added)) }
        return DropIdentity(vault: initial,box: box)
    }

    public func viewingKey() throws -> DiversifiedStealth.ViewingKey {
        try vault.deriveViewingKey(from: box,vaultId32: Self.id)
    }

    public func address() throws -> SmashdropPayload {
        let div = SymmetricKey(size: .bits128).withUnsafeBytes { Data($0) }
        return try .stealthAddress(DiversifiedStealth.address(sk: viewingKey(),diversifier16: div))
    }

    /// Keep only the original encrypted delivery. Reopening always repeats validation.
    public func claim(_ payload: SmashdropPayload, context: Data? = nil) throws -> SmashdropCodec.Claim {
        let claim = try SmashdropCodec.claim(payload,key: viewingKey(),context: context)
        let frame = SmashdropCodec.encodeBinary(payload)
        let record: [String:Any] = [
            kSecClass as String: kSecClassGenericPassword,
            kSecAttrService as String: "town.lunar.smashies.drop.inbox",
            kSecAttrAccount as String: SmashiesCrypto.hexEncode(SmashiesCrypto.sha256(frame)),
            kSecAttrAccessible as String: kSecAttrAccessibleWhenUnlockedThisDeviceOnly,
            kSecValueData as String: frame,
        ]
        let status = SecItemAdd(record as CFDictionary,nil)
        guard status == errSecSuccess || status == errSecDuplicateItem else {
            throw NSError(domain: NSOSStatusErrorDomain,code: Int(status))
        }
        return claim
    }
}
