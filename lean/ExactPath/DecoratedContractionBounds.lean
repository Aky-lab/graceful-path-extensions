import ExactPath.DecoratedContractionCoordinates

namespace ExactPath.DecoratedContraction
open PacketContraction
attribute [local instance] Classical.propDecidable

 theorem width_plus_other_count {n : ℕ} (w : Fin n → ℕ) (hw : ∀i,0<w i) (i : Fin n) :
    w i+(n-1)≤∑j,w j := by
  classical
  have hrest : n-1≤∑j∈Finset.univ.erase i,w j := by
    calc
      n-1 = ∑j∈Finset.univ.erase i,1 := by simp
      _ ≤ ∑j∈Finset.univ.erase i,w j := Finset.sum_le_sum (fun j _ => hw j)
  have hs := Finset.sum_erase_add (s := Finset.univ) w (Finset.mem_univ i)
  omega

variable {I : Type} {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (length : {i : I // i≠root} → ℕ)
    (central : {i : I // i≠root})
    (k : {i : I // i≠root} → ℕ) (w : ∀e,Fin (k e) → ℕ)
    (hw : ∀e i,0<w e i)
    (hsum : ∀e,∑i,w e i=centralLengths (packetData E length) central e)

include hw hsum in
 theorem terminal_tail_bound (hk : ∀e,3≤k e) (e : {i : I // i≠root}) (i : Fin (k e)) :
    w e i-1≤length e := by
  have h := width_plus_other_count (w e) (hw e) i
  have hn := hk e
  have hs := hsum e
  unfold centralLengths packetData OrderedBranchPacketData.ofRooted at hs
  dsimp only at hs
  split_ifs at hs <;> omega

include hw in
 theorem ordinary_prefix_lower (e : {i : I // i≠root}) (i : Fin (k e))
    (hfirst : ¬(e=central ∧ i.val=0)) :
    (if e=central then 1 else 0)≤packetPrefix (w e) i := by
  by_cases he : e=central
  · rw [if_pos he]
    have hn : i.val≠0 := fun h => hfirst ⟨he,h⟩
    have hi : 0 < (i : ℕ) := Nat.pos_of_ne_zero hn
    let z : Fin (k e) := ⟨0,by have := i.isLt; omega⟩
    have hg := packetPrefix_gap (w e) (i := z) (j := i) (by exact hi)
    have hp := hw e z
    omega
  · rw [if_neg he]
    exact Nat.zero_le _

include hw hsum in
 theorem ordinary_interval_bound (e : {i : I // i≠root}) (i : Fin (k e))
    (hfirst : ¬(e=central ∧ i.val=0)) (hlast : i.val+1≠k e) :
    (packetPrefix (w e) i-(if e=central then 1 else 0)) +w e i≤length e := by
  have hl := ordinary_prefix_lower central k w hw e i hfirst
  let j : Fin (k e) := ⟨i.val+1,by have := i.isLt; omega⟩
  let x : Fin (w e j) := ⟨0,hw e j⟩
  have hb := (finSigmaFinEquiv ⟨j,x⟩).isLt
  rw [coordinate_eq_prefix] at hb
  have hp := packetPrefix_next (w e) (i := i) (j := j) rfl
  have hs := hsum e
  unfold centralLengths packetData OrderedBranchPacketData.ofRooted at hs
  dsimp only at hs
  dsimp only [x] at hb
  split_ifs at hs hl ⊢ <;> omega

end ExactPath.DecoratedContraction
