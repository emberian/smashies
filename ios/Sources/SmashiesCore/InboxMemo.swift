// SPDX-License-Identifier: AGPL-3.0-only
// Client-only 48-byte ChaCha20-Poly1305 Inbox memo matching `lean/Smashies/Protocol/Inbox.lean` byte-for-byte.

import CryptoKit
import Foundation

public enum InboxMemo {
    private static let domainPrefix = Data("smashies/inbox/v1".utf8)

    public static func seal(
        deliveryKey32: Data,
        nonce12: Data,
        context128: Data,
        message20: Data
    ) -> Data? {
        guard deliveryKey32.count == 32,
              nonce12.count == 12,
              context128.count == SpliffConstants.inboxContextBytes,
              message20.count == SpliffConstants.inboxMemoBytes else {
            return nil
        }
        guard let nonce = try? ChaChaPoly.Nonce(data: nonce12) else { return nil }
        var aad = Data(capacity: domainPrefix.count + context128.count)
        aad.append(domainPrefix)
        aad.append(context128)
        let key = SymmetricKey(data: deliveryKey32)
        guard let sealed = try? ChaChaPoly.seal(message20, using: key, nonce: nonce, authenticating: aad) else {
            return nil
        }
        var out = Data(capacity: SpliffConstants.inboxEnvelopeBytes)
        out.append(nonce12)
        out.append(sealed.ciphertext)
        out.append(sealed.tag)
        return out
    }

    public static func open(
        deliveryKey32: Data,
        context128: Data,
        envelope48: Data
    ) -> Data? {
        guard deliveryKey32.count == 32,
              context128.count == SpliffConstants.inboxContextBytes,
              envelope48.count == SpliffConstants.inboxEnvelopeBytes else {
            return nil
        }
        let nonce12 = envelope48.subdata(in: 0..<12)
        let cipher20 = envelope48.subdata(in: 12..<32)
        let tag16 = envelope48.subdata(in: 32..<48)
        guard let nonce = try? ChaChaPoly.Nonce(data: nonce12),
              let box = try? ChaChaPoly.SealedBox(nonce: nonce, ciphertext: cipher20, tag: tag16) else {
            return nil
        }
        var aad = Data(capacity: domainPrefix.count + context128.count)
        aad.append(domainPrefix)
        aad.append(context128)
        let key = SymmetricKey(data: deliveryKey32)
        return try? ChaChaPoly.open(box, using: key, authenticating: aad)
    }
}
