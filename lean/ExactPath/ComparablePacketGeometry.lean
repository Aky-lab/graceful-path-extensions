import ExactPath.ComparableSizeCorrected
import ExactPath.QuotientPacketBridge

namespace ExactPath.ComparablePacketGeometry
open scoped BigOperators
open SparseSizeCorrection

theorem ofFn_take_change {q : ℕ} (a a' : Fin q → ℕ) (d : Fin q → ℤ)
    (ha : ∀ i,(a' i:ℤ)=(a i:ℤ)+d i) (j : ℕ) :
    (((List.ofFn a').take j).sum:ℤ)=
      (((List.ofFn a).take j).sum:ℤ)+((List.ofFn d).take j).sum := by
  rw [List.sum_take_ofFn,List.sum_take_ofFn,List.sum_take_ofFn]
  push_cast
  simp_rw [ha]
  rw [Finset.sum_add_distrib]

theorem ofFn_drop_change {q : ℕ} (a a' : Fin q → ℕ) (d : Fin q → ℤ)
    (ha : ∀ i,(a' i:ℤ)=(a i:ℤ)+d i) (j : ℕ) :
    (((List.ofFn a').drop j).sum:ℤ)=
      (((List.ofFn a).drop j).sum:ℤ)+((List.ofFn d).drop j).sum := by
  have htake := ofFn_take_change a a' d ha j
  have htotal := ofFn_take_change a a' d ha q
  simp only [List.take_of_length_le (by simp : (List.ofFn a').length≤q),
    List.take_of_length_le (by simp : (List.ofFn a).length≤q),
    List.take_of_length_le (by simp : (List.ofFn d).length≤q)] at htotal
  have h₁ := List.sum_take_add_sum_drop (List.ofFn a') j
  have h₂ := List.sum_take_add_sum_drop (List.ofFn a) j
  have h₃ := List.sum_take_add_sum_drop (List.ofFn d) j
  have h₁' : (((List.ofFn a').take j).sum:ℤ)+((List.ofFn a').drop j).sum=
      ((List.ofFn a').sum:ℤ) := by exact_mod_cast h₁
  have h₂' : (((List.ofFn a).take j).sum:ℤ)+((List.ofFn a).drop j).sum=
      ((List.ofFn a).sum:ℤ) := by exact_mod_cast h₂
  omega

/-- Both bands receive the same signed change. Thus the actual physical
prefix changes by the prefix of the literal mirrored correction list. -/
theorem physical_prefix_change {q : ℕ} (a b a' b' : Fin q → ℕ) (d : Fin q → ℤ)
    (ha : ∀ i,(a' i:ℤ)=(a i:ℤ)+d i)
    (hb : ∀ i,(b' i:ℤ)=(b i:ℤ)+d i) (j : ℕ) :
    (((NestedPacket.physicalWidths a' b').take j).sum:ℤ)=
      (((NestedPacket.physicalWidths a b).take j).sum:ℤ)+
        ((List.ofFn d++(List.ofFn d).reverse).take j).sum := by
  simp only [NestedPacket.physicalWidths,List.take_append,List.length_ofFn,
    List.sum_append,List.take_reverse,List.sum_reverse]
  simp only [Nat.cast_add]
  rw [ofFn_take_change a a' d ha,ofFn_drop_change b b' d hb]
  ring

theorem ofFn_widthChange (c : ℕ → ℤ) (q : ℕ) :
    List.ofFn (fun i : Fin q => widthChange c i.val)=depthChanges c q := by
  apply List.ext_getElem
  · simp [depthChanges]
  · intro i hi hj
    simp [depthChanges]

theorem physical_prefix_change_eq {q : ℕ} (a b a' b' : Fin q → ℕ) (c : ℕ → ℤ)
    (ha : ∀ i,(a' i:ℤ)=(a i:ℤ)+widthChange c i.val)
    (hb : ∀ i,(b' i:ℤ)=(b i:ℤ)+widthChange c i.val)
    (h0 : c 0=0) (hq : c q=0) (j : ℕ) (hj : j≤2*q) :
    (((NestedPacket.physicalWidths a' b').take j).sum:ℤ)=
      (((NestedPacket.physicalWidths a b).take j).sum:ℤ)+blockStartChange c q j := by
  have hh := physical_prefix_change a b a' b' (fun i => widthChange c i.val) ha hb j
  rw [ofFn_widthChange] at hh
  rw [← physicalChanges,physical_prefix_eq c q j h0 hq hj] at hh
  exact hh

/-- The change of each actual vacancy is the corresponding twice-depth
suffix change, independently of the local band orientations. -/
theorem innerOrder_change {q : ℕ} (a b a' b' : Fin q → ℕ) (c : ℕ → ℤ)
    (ha : ∀ i,(a' i:ℤ)=(a i:ℤ)+widthChange c i.val)
    (hb : ∀ i,(b' i:ℤ)=(b i:ℤ)+widthChange c i.val) (j : Fin q) :
    (NestedPacket.innerOrder (fun i => a' i+b' i) j:ℤ)=
      (NestedPacket.innerOrder (fun i => a i+b i) j:ℤ)+suffixChange c q (j.val+1) := by
  have hc (i : Fin q) : ((a' i+b' i:ℕ):ℤ)=((a i+b i:ℕ):ℤ)+2*widthChange c i.val := by
    push_cast
    rw [ha,hb]
    ring
  have hh := ofFn_drop_change (fun i => a i+b i) (fun i => a' i+b' i)
    (fun i => 2*widthChange c i.val) hc (j.val+1)
  rw [NestedPacket.drop_sum_eq_innerOrder,NestedPacket.drop_sum_eq_innerOrder] at hh
  have hd : ((List.ofFn (fun i : Fin q => 2*widthChange c i.val)).drop (j.val+1)).sum=
      2*((depthChanges c q).drop (j.val+1)).sum := by
    rw [show List.ofFn (fun i : Fin q => 2*widthChange c i.val)=
      (List.ofFn (fun i : Fin q => widthChange c i.val)).map (fun z => 2*z) by
        simp [List.map_ofFn,Function.comp_def]]
    rw [← List.map_drop,List.sum_map_mul_left,ofFn_widthChange]
    simp
  rw [hd,literal_suffix_eq c q (j.val+1) (by have := j.isLt; omega)] at hh
  exact hh

end ExactPath.ComparablePacketGeometry
