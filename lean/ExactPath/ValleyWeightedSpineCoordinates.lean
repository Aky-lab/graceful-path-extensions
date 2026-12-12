import ExactPath.PacketContractionCoordinates
import ExactPath.ValleyWeightedSpinePackets

namespace ExactPath.ValleyPattern.WeightedSpine
open scoped BigOperators
open PacketContraction
variable {n : ℕ} (L : Fin n → ℕ)

abbrev SpineVertex := Option (Σ i : Fin n,Fin (L i))

/-- Each path packet is reversed because the canonical root is the right tip. -/
def spineEquiv : SpineVertex L ≃ Fin ((∑i,L i)+1) where
  toFun
    | none => Fin.last _
    | some ⟨i,j⟩ => (finSigmaFinEquiv ⟨i,j.rev⟩).castSucc
  invFun x := if h : x.val<∑i,L i then
    let p := finSigmaFinEquiv.symm ⟨x.val,h⟩
    some ⟨p.1,p.2.rev⟩ else none
  left_inv := by
    intro x
    cases x with
    | none => simp
    | some x =>
      rcases x with ⟨i,j⟩
      simp only [Fin.val_castSucc]
      rw [dif_pos (finSigmaFinEquiv ⟨i,j.rev⟩).isLt]
      rw [finSigmaFinEquiv.symm_apply_apply]
      simp
  right_inv := by
    intro x
    dsimp only
    split_ifs with h
    · simp only [Fin.rev_rev]
      have he := finSigmaFinEquiv.apply_symm_apply (⟨x.val,h⟩ : Fin (∑i,L i))
      apply Fin.ext
      simpa only [Fin.val_castSucc] using congrArg (fun z : Fin (∑i,L i) => z.val) he
    · apply Fin.ext
      have := x.isLt
      simp only [Fin.val_last]
      omega

@[simp] theorem spineEquiv_none : spineEquiv L none=Fin.last _ := rfl
@[simp] theorem spineEquiv_some (i : Fin n) (j : Fin (L i)) :
    spineEquiv L (some ⟨i,j⟩)=(finSigmaFinEquiv ⟨i,j.rev⟩).castSucc := rfl

def prefixAt (i : Fin (n+1)) : ℕ := ∑j∈Finset.univ.filter (fun j : Fin n => j.val < i.val),L j

@[simp] theorem prefixAt_castSucc (i : Fin n) : prefixAt L i.castSucc=packetPrefix L i := rfl
@[simp] theorem prefixAt_last : prefixAt L (Fin.last n)=∑i,L i := by
  simp [prefixAt]

 theorem prefixAt_le (i : Fin (n+1)) : prefixAt L i≤∑j,L j :=
  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

noncomputable def spineTip (hL : ∀i,0<L i) (i : Fin (n+1)) : SpineVertex L :=
  if h : i.val<n then some ⟨⟨i.val,h⟩,pathLast (hL _)⟩ else none

 theorem spineEquiv_tip (hL : ∀i,0<L i) (i : Fin (n+1)) :
    (spineEquiv L (spineTip L hL i)).val=prefixAt L i := by
  classical
  induction i using Fin.lastCases with
  | last => simp [spineTip]
  | cast i =>
    simp only [spineTip,Fin.val_castSucc,dif_pos i.isLt,spineEquiv_some,Fin.val_castSucc,
      coordinate_eq_prefix,prefixAt_castSucc]
    simp only [pathLast,Fin.rev,Fin.val_mk, Nat.add_eq_left]
    have := hL i
    omega

/-- The computed prefix sums include the original endpoint vertices exactly. -/
theorem spineEquiv_eq_prefix_iff (hL : ∀i,0<L i) (x : SpineVertex L) (i : Fin (n+1)) :
    (spineEquiv L x).val=prefixAt L i ↔ x=spineTip L hL i := by
  rw [← spineEquiv_tip L hL i]
  exact (Fin.ext_iff.symm.trans (spineEquiv L).injective.eq_iff)

end ExactPath.ValleyPattern.WeightedSpine
