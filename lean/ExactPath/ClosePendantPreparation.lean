import ExactPath.StarSeedPreparation
import ExactPath.TwoWingOffsets

/-! A first pendant path with no upper length bound prepares every original
port in a fixed inward window. Its prescribed length is retained exactly. -/
namespace ExactPath.ClosePendant
universe u

/-- Uniform preparation by a parity-selected stub and two exact even tails.
The bound on old-port inward offsets is independent of the final first-path
length, so that path need not belong to the remaining arms' close interval. -/
theorem exists_prepared_core {V : Type u} [Fintype V]
    (G : SimpleGraph V) (hG : G.IsTree) (r : V) (Δ L₀ : ℕ)
    (hL : 100*(Δ+UniformTailSeed.c (Fintype.card V)+1)≤L₀) :
    ∃ n : ℕ,∃ F : AlphaLabeling (pendantGraph G r L₀) n,∀ v : V,
      (11*Δ+3)+UniformTailSeed.c (Fintype.card V)+1≤F.inward (.inl v) ∧
      F.inward (.inl v)≤(11*Δ+3)+2*UniformTailSeed.c (Fintype.card V)+1 := by
  let C := UniformTailSeed.c (Fintype.card V)
  obtain ⟨S,hpar⟩ := StarConnector.exists_seed G r (Fintype.card V) (L₀%2)
    (Nat.mod_lt _ (by omega)) (le_refl _) hG
  let p := (11*Δ+3)+C+1
  let q := (L₀-S.length)/2-p
  have hs : S.length<C := S.length_lt
  have hSL : S.length≤L₀ := by dsimp [C] at hs;omega
  have hsplit : S.length+(2*p+2*q)=L₀ := by dsimp [p,q,C];omega
  have hout (v : V ⊕ Fin S.length) : S.labeling.outward v<C :=
    (S.labeling.outward_lt v).trans_le (S.class_le v)
  have hin (v : V ⊕ Fin S.length) : S.labeling.inward v<C := by
    have := S.labeling.outward_add_inward v
    have := S.class_le v
    omega
  have hp : S.labeling.outward (pendantTip S.length S.positive)<p := by
    have := hout (pendantTip S.length S.positive)
    dsimp [p]
    omega
  have hq : p+S.labeling.inward (pendantTip S.length S.positive)<q := by
    have := hin (pendantTip S.length S.positive)
    dsimp [p,q,C] at *
    omega
  obtain ⟨hpos,D,_,hD,_,_,_,_⟩ := exists_two_wing_offsets S.labeling
    (pendantTip S.length S.positive) p q hp hq
  let F := D.concatPendant G r S.length (2*p+2*q) S.positive
  have result : ∃ n : ℕ,∃ F : AlphaLabeling
      (pendantGraph G r (S.length+(2*p+2*q))) n,∀ v : V,
      (11*Δ+3)+C+1≤F.inward (.inl v) ∧ F.inward (.inl v)≤(11*Δ+3)+2*C+1 := by
    refine ⟨_,F,?_⟩
    intro v
    change (11*Δ+3)+C+1≤D.inward (.inl (.inl v)) ∧
      D.inward (.inl (.inl v))≤(11*Δ+3)+2*C+1
    rw [(hD (.inl v)).2.2.1]
    have := hout (.inl v)
    dsimp [p]
    omega
  rw [hsplit] at result
  exact result

end ExactPath.ClosePendant
