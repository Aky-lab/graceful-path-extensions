import ExactPath.IntervalExperimentBitsetTransforms

namespace ExactPath.IntervalExperiment.Kernel
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem columnMask_bits_0 : ∀ i : Fin 256, (columnMask 0).testBit i = decide (i.val % 16 < 0) := by decide +kernel
theorem columnMask_bits_1 : ∀ i : Fin 256, (columnMask 1).testBit i = decide (i.val % 16 < 1) := by decide +kernel
theorem columnMask_bits_2 : ∀ i : Fin 256, (columnMask 2).testBit i = decide (i.val % 16 < 2) := by decide +kernel
theorem columnMask_bits_3 : ∀ i : Fin 256, (columnMask 3).testBit i = decide (i.val % 16 < 3) := by decide +kernel
theorem columnMask_bits_4 : ∀ i : Fin 256, (columnMask 4).testBit i = decide (i.val % 16 < 4) := by decide +kernel
theorem columnMask_bits_5 : ∀ i : Fin 256, (columnMask 5).testBit i = decide (i.val % 16 < 5) := by decide +kernel
theorem columnMask_bits_6 : ∀ i : Fin 256, (columnMask 6).testBit i = decide (i.val % 16 < 6) := by decide +kernel
theorem columnMask_bits_7 : ∀ i : Fin 256, (columnMask 7).testBit i = decide (i.val % 16 < 7) := by decide +kernel
theorem columnMask_bits_8 : ∀ i : Fin 256, (columnMask 8).testBit i = decide (i.val % 16 < 8) := by decide +kernel
theorem columnMask_bits_9 : ∀ i : Fin 256, (columnMask 9).testBit i = decide (i.val % 16 < 9) := by decide +kernel
theorem columnMask_bits_10 : ∀ i : Fin 256, (columnMask 10).testBit i = decide (i.val % 16 < 10) := by decide +kernel
theorem columnMask_bits_11 : ∀ i : Fin 256, (columnMask 11).testBit i = decide (i.val % 16 < 11) := by decide +kernel
theorem columnMask_bits_12 : ∀ i : Fin 256, (columnMask 12).testBit i = decide (i.val % 16 < 12) := by decide +kernel
theorem columnMask_bits_13 : ∀ i : Fin 256, (columnMask 13).testBit i = decide (i.val % 16 < 13) := by decide +kernel
theorem columnMask_bits_14 : ∀ i : Fin 256, (columnMask 14).testBit i = decide (i.val % 16 < 14) := by decide +kernel
theorem columnMask_bits_15 : ∀ i : Fin 256, (columnMask 15).testBit i = decide (i.val % 16 < 15) := by decide +kernel
theorem columnMask_bits_16 : ∀ i : Fin 256, (columnMask 16).testBit i = decide (i.val % 16 < 16) := by decide +kernel

end ExactPath.IntervalExperiment.Kernel
