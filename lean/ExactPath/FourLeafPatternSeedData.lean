import ExactPath.FourLeafPatternStubs
import ExactPath.FourLeafPatternTotals

/-! # Normalized label sizes and exact orders of the prepared component seeds -/
noncomputable section
namespace ExactPath.FourLeafPattern
open ComponentSubdivision ComponentQuotient ComponentAbsorption ComponentMinorPattern
  TreeBranchPattern Filter Asymptotics
universe u

theorem alpha_labeling_actual_order {W : Type u} (H : SimpleGraph W) (h : Alpha H) :
    Nonempty (AlphaLabeling H (Nat.card W-1)) := by
  obtain ⟨n,⟨a⟩⟩ := h
  have hv : Nat.card W=n+1 := (Nat.card_congr a.label).trans (Nat.card_fin _)
  have hn : Nat.card W-1=n := by omega
  rw [hn]
  exact ⟨a⟩

variable {V : Type u} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (S : Set G.edgeSet) (hG : G.IsTree) (D : NormalizedBad G S)

def preparedBound (B : ℕ) (t : ℕ) : ℕ := seedOrderBound G S D t+B+2

theorem preparedBound_two (B t : ℕ) : 2≤preparedBound G S D B t := by
  unfold preparedBound
  omega

theorem preparedBound_sublinear (B : ℕ) :
    (fun t => (preparedBound G S D B t:ℝ)) =o[atTop]
      (fun t => ((∑ e,D.counts t e:ℕ):ℝ)) := by
  simpa only [preparedBound,Nat.add_assoc] using stubOrderBound_sublinear G S D (B+2)

def preparedOrder (q : Component G D.majorCut → ℕ) (t : ℕ)
    (c : Component G D.majorCut) : ℕ := originalOrder G S D t c+q c-1

include hG in
theorem preparedOrder_succ (q : Component G D.majorCut → ℕ) (t : ℕ)
    (c : Component G D.majorCut) :
    preparedOrder G S D q t c+1=originalOrder G S D t c+q c := by
  have := originalOrder_pos G S hG D t c
  unfold preparedOrder
  omega

include hG in
theorem preparedOrder_le (q : Component G D.majorCut → ℕ) (B : ℕ)
    (hq : ∀ c,q c≤B) (t : ℕ) (c : Component G D.majorCut) :
    preparedOrder G S D q t c+1≤preparedBound G S D B t := by
  rw [preparedOrder_succ G S hG D]
  have := originalOrder_le G S hG D t c
  have := hq c
  unfold preparedBound
  omega

def preparedGraph (O : Orientation G)
    (mark : ∀ c : Component G D.majorCut,Fiber G D.majorCut c)
    (q : Component G D.majorCut → ℕ) (t : ℕ) (c : Component G D.majorCut) :=
  pendantGraph (seedGraph G D.majorCut O (D.counts t) c) (.inl (mark c)) (q c)

include hG in
theorem preparedGraph_isTree (O : Orientation G)
    (mark : ∀ c : Component G D.majorCut,Fiber G D.majorCut c)
    (q : Component G D.majorCut → ℕ) (t : ℕ) (c : Component G D.majorCut) :
    (preparedGraph G S D O mark q t c).IsTree :=
  pendantGraph_isTree _ _ _ (seedGraph_isTree G D.majorCut O (D.counts t) hG c)

theorem preparedGraph_labeling (O : Orientation G)
    (mark : ∀ c : Component G D.majorCut,Fiber G D.majorCut c)
    (q : Component G D.majorCut → ℕ) (t : ℕ) (c : Component G D.majorCut)
    (ha : Alpha (preparedGraph G S D O mark q t c)) :
    Nonempty (AlphaLabeling (preparedGraph G S D O mark q t c)
      (preparedOrder G S D q t c)) := by
  have hh := alpha_labeling_actual_order _ ha
  simpa only [Nat.card_sum,Nat.card_fin,preparedOrder,originalOrder] using hh

end ExactPath.FourLeafPattern
