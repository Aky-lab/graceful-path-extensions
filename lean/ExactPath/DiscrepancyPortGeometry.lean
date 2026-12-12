import ExactPath.NestedPacketPacking
import ExactPath.PrescribedPort
import ExactPath.ClassIndexChainEquivalence
import Mathlib.Tactic

/-! Exact physical-coordinate port realization, with no bridge-distance premise. -/
namespace ExactPath.NestedPacket
open scoped BigOperators

/-- Beginning of a reflected high block, in increasing global rank. -/
def rightBlockStart {h : ℕ} (a b : Fin h → ℕ) (i : Fin h) : ℕ :=
  ((∑ j, a j)+(∑ j, b j))-(blockPrefix b i+b i)

theorem prefix_block_le {h : ℕ} (a : Fin h → ℕ) (i : Fin h) :
    blockPrefix a i+a i ≤ ∑ j, a j := by
  have := total_partition a i
  omega

@[simp] theorem blockPrefix_zero {h : ℕ} (a : Fin (h+1) → ℕ) :
    blockPrefix a 0 = 0 := by simp [blockPrefix]

/-- A high block's natural physical coordinate is its inward class index. -/
theorem rank_high_physical {h : ℕ} (a b : Fin h → ℕ) (i : Fin h) (x : Fin (b i)) :
    (rank a b ⟨i,.inr x⟩).val = rightBlockStart a b i+(b i-1-x.val) := by
  rw [rank_high]
  have := prefix_block_le b i
  have := x.isLt
  unfold rightBlockStart
  omega

/-- Reflection turns low blocks into physical high blocks and conversely. -/
theorem rank_reflect_low {h : ℕ} (a b : Fin h → ℕ) (i : Fin h) (x : Fin (a i)) :
    ((∑ j,a j)+(∑ j,b j))-1-(rank a b ⟨i,.inl x⟩).val =
      rightBlockStart b a i+(a i-1-x.val) := by
  rw [rank_low]
  have := prefix_block_le a i
  have := x.isLt
  unfold rightBlockStart
  omega

theorem rank_reflect_high {h : ℕ} (a b : Fin h → ℕ) (i : Fin h) (x : Fin (b i)) :
    ((∑ j,a j)+(∑ j,b j))-1-(rank a b ⟨i,.inr x⟩).val = blockPrefix b i+x.val := by
  rw [rank_high]
  have := prefix_block_le b i
  have := x.isLt
  omega

universe u
variable {h : ℕ} {V : Fin (h+1) → Type u} {G : ∀ i, SimpleGraph (V i)}
  {a b : Fin (h+1) → ℕ} (f : ∀ i, AlphaIndexing (G i) (a i) (b i))

/-- Low parent, low target: an outward margin realizes the vacancy. -/
theorem port_low_low (r : V 0) (i : Fin (h+1)) (w : V i)
    (x : Fin (a 0)) (y : Fin (a i)) (d ρ : ℕ)
    (hr : (f 0).vertex r = .inl x) (hw : (f i).vertex w = .inl y)
    (hy : y.val=ρ) (he : blockPrefix a i+ρ=x.val+d) :
    Nat.dist (vertexRank f ⟨0,r⟩).val (vertexRank f ⟨i,w⟩).val = d := by
  change Nat.dist (rank a b ⟨0,(f 0).vertex r⟩).val
    (rank a b ⟨i,(f i).vertex w⟩).val = _
  rw [hr,hw,rank_low,rank_low,blockPrefix_zero,zero_add,hy,he]
  simp [Nat.dist]

/-- Low parent, high target: invert the target band, preserving its width. -/
theorem port_low_high (r : V 0) (i : Fin (h+1)) (w : V i)
    (x : Fin (a 0)) (y : Fin (b i)) (d ρ : ℕ)
    (hr : (f 0).vertex r = .inl x) (hw : (f i).vertex w = .inr y)
    (hy : b i-1-y.val=ρ) (he : rightBlockStart a b i+ρ=x.val+d) :
    Nat.dist (vertexRank f ⟨0,r⟩).val (vertexRank f ⟨i,w⟩).val = d := by
  change Nat.dist (rank a b ⟨0,(f 0).vertex r⟩).val
    (rank a b ⟨i,(f i).vertex w⟩).val = _
  rw [hr,hw,rank_low,rank_high_physical,blockPrefix_zero,zero_add,hy,he]
  simp [Nat.dist]

/-- High parent, high target: perform the low/low construction in reverse. -/
theorem port_high_high (r : V 0) (i : Fin (h+1)) (w : V i)
    (x : Fin (b 0)) (y : Fin (b i)) (d ρ : ℕ)
    (hr : (f 0).vertex r = .inr x) (hw : (f i).vertex w = .inr y)
    (hy : y.val=ρ) (he : blockPrefix b i+ρ=x.val+d) :
    Nat.dist (vertexRank f ⟨0,r⟩).val (vertexRank f ⟨i,w⟩).val = d := by
  change Nat.dist (rank a b ⟨0,(f 0).vertex r⟩).val
    (rank a b ⟨i,(f i).vertex w⟩).val = _
  rw [hr,hw,rank_high,rank_high,blockPrefix_zero,zero_add,hy,he]
  have hb := prefix_block_le b i
  have hx := x.isLt
  have hy' := y.isLt
  simp only [Nat.dist]
  omega

/-- High parent, low target: use the reflected low block's inward margin. -/
theorem port_high_low (r : V 0) (i : Fin (h+1)) (w : V i)
    (x : Fin (b 0)) (y : Fin (a i)) (d ρ : ℕ)
    (hr : (f 0).vertex r = .inr x) (hw : (f i).vertex w = .inl y)
    (hy : a i-1-y.val=ρ) (he : rightBlockStart b a i+ρ=x.val+d) :
    Nat.dist (vertexRank f ⟨0,r⟩).val (vertexRank f ⟨i,w⟩).val = d := by
  change Nat.dist (rank a b ⟨0,(f 0).vertex r⟩).val
    (rank a b ⟨i,(f i).vertex w⟩).val = _
  rw [hr,hw,rank_high,rank_low,blockPrefix_zero,zero_add]
  have hb := prefix_block_le a i
  have hx := x.isLt
  have hy' := y.isLt
  unfold rightBlockStart at he
  simp only [Nat.dist]
  omega

end ExactPath.NestedPacket

namespace ExactPath.Discrepancy
/-- The source's exact safety window, using natural physical ranks. -/
theorem exists_port_margin (E c x B d : ℕ)
    (hxlo : E+2*c+3 ≤ x) (hxhi : x ≤ E+4*c+3)
    (herrorlo : B ≤ d+E) (herrorhi : d ≤ B+E) :
    ∃ ρ : ℕ, B+ρ=x+d ∧ 2*c+3 ≤ ρ ∧ ρ ≤ 2*E+4*c+3 := by
  refine ⟨x+d-B,?_,?_,?_⟩ <;> omega

/-- The uniform width bound supplies precisely PrescribedPort's hypotheses. -/
theorem prescribed_port_room {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (f : AlphaLabeling G n) (r : V) (E c W ρ : ℕ)
    (hn : n+1≤c) (hlo : 2*c+3≤ρ) (hhi : ρ≤2*E+4*c+3)
    (hW : 4*E+9*c+8≤W) :
    f.classSize r≤ρ ∧ 2*ρ+f.outward r+1<W := by
  have hc := f.cut_le
  have hv := (f.label r).isLt
  have ho := f.outward_lt r
  have hs : f.classSize r≤c := by
    unfold AlphaLabeling.classSize
    split_ifs <;> omega
  constructor <;> omega
end ExactPath.Discrepancy

namespace ExactPath.AlphaLabeling
variable {V : Type*} {G : SimpleGraph V} {n : ℕ}

/-- Alpha indexing uses exactly the outward offset, on either band. -/
theorem toAlphaIndexing_outward (f : AlphaLabeling G n) (v : V) :
    classIndex (f.toAlphaIndexing.vertex v)=f.outward v := by
  have hr := f.indexVertex_rank v
  have hc := f.cut_le
  have hv := (f.label v).isLt
  change classIndex (f.indexVertex v)=_
  cases hi : f.indexVertex v with
  | inl x =>
    rw [hi,classRank_inl] at hr
    have hx := x.isLt
    simp only [classIndex,Sum.elim_inl]
    unfold outward
    split_ifs <;> omega
  | inr x =>
    rw [hi,classRank_inr] at hr
    have hx := x.isLt
    simp only [classIndex,Sum.elim_inr]
    unfold outward
    split_ifs <;> omega

theorem toAlphaIndexing_isLeft (f : AlphaLabeling G n) (v : V) :
    (f.toAlphaIndexing.vertex v).isLeft=true ↔ f.low v := by
  have hr := f.indexVertex_rank v
  have hc := f.cut_le
  change (f.indexVertex v).isLeft=true ↔ _
  cases hi : f.indexVertex v with
  | inl x =>
    rw [hi,classRank_inl] at hr
    have hx := x.isLt
    simp only [Sum.isLeft_inl, true_iff]
    unfold low
    omega
  | inr x =>
    rw [hi,classRank_inr] at hr
    have hx := x.isLt
    simp only [Sum.isLeft_inr, Bool.false_eq_true, false_iff]
    unfold low
    omega
end ExactPath.AlphaLabeling
