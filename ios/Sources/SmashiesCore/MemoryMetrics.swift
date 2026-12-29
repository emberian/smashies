// SPDX-License-Identifier: AGPL-3.0-only
// Live Darwin Mach memory metrics (`mach_task_basic_info` & `task_vm_info.phys_footprint`)
// for verifying iMessage and App Clip Extension Jetsam limits (< 48 MiB).

import Darwin
import Foundation

public struct MemorySnapshot: Sendable, Equatable {
    public let residentBytes: UInt64
    public let physFootprintBytes: UInt64
    public let residentMaxBytes: UInt64

    public var residentMiB: Double {
        Double(residentBytes) / (1024.0 * 1024.0)
    }

    public var physFootprintMiB: Double {
        Double(physFootprintBytes) / (1024.0 * 1024.0)
    }

    public var withinExtensionJetsamBudget: Bool {
        physFootprintBytes < SpliffConstants.iosExtensionJetsamBytes
    }
}

public enum MemoryMetrics {
    /// Reads live process `mach_task_basic_info` (resident size + resident max)
    /// and `task_vm_info` (`phys_footprint`, the exact counter enforced by iOS Jetsam).
    public static func sample() -> MemorySnapshot {
        var basic = mach_task_basic_info()
        var basicCount = mach_msg_type_number_t(MemoryLayout<mach_task_basic_info>.size / MemoryLayout<natural_t>.size)
        let basicStatus = withUnsafeMutablePointer(to: &basic) { ptr in
            ptr.withMemoryRebound(to: integer_t.self, capacity: Int(basicCount)) { intPtr in
                task_info(mach_task_self_, task_flavor_t(MACH_TASK_BASIC_INFO), intPtr, &basicCount)
            }
        }

        let resident = (basicStatus == KERN_SUCCESS) ? UInt64(basic.resident_size) : 0
        let residentMax = (basicStatus == KERN_SUCCESS) ? UInt64(basic.resident_size_max) : 0
        let footprint = currentFootprint() ?? resident
        return MemorySnapshot(
            residentBytes: resident,
            physFootprintBytes: footprint,
            residentMaxBytes: residentMax
        )
    }

    /// Only report a measured physical footprint. RSS is a different counter.
    public static func currentFootprint() -> UInt64? {
        var vm = task_vm_info_data_t()
        var vmCount = mach_msg_type_number_t(MemoryLayout<task_vm_info_data_t>.size / MemoryLayout<natural_t>.size)
        let vmStatus = withUnsafeMutablePointer(to: &vm) { ptr in
            ptr.withMemoryRebound(to: integer_t.self, capacity: Int(vmCount)) { intPtr in
                task_info(mach_task_self_, task_flavor_t(TASK_VM_INFO), intPtr, &vmCount)
            }
        }
        return vmStatus == KERN_SUCCESS ? UInt64(vm.phys_footprint) : nil
    }
}
