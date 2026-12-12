import ExactPath.ClosePendantGeometry

namespace ExactPath.ClosePendant
open Discrepancy NestedPacket
open scoped BigOperators

/-- The actual core and the named new path vertices. -/
def Vertex {h : ℕ} (R : Type) (k : Fin h → ℕ) : Fin (h+1) → Type :=
  Fin.cases R (fun i => Fin (k i))

instance vertexFinite {h : ℕ} (R : Type) [Finite R] (k : Fin h → ℕ) (i : Fin (h+1)) :
    Finite (Vertex R k i) := by
  induction i using Fin.cases with
  | zero => exact inferInstanceAs (Finite R)
  | succ i => exact inferInstanceAs (Finite (Fin (k i)))

def pieces {h : ℕ} {R : Type} (H : SimpleGraph R) (k : Fin h → ℕ) :
    ∀ i,SimpleGraph (Vertex R k i) :=
  Fin.cases H (fun i => SimpleGraph.pathGraph (k i))

/-- Attach the first vertex of each nonempty path to its named old parent.
A path of order k contributes exactly k new edges, including its bridge. -/
def graph {h : ℕ} {R : Type} (H : SimpleGraph R) (parent : Fin h → R)
    (k : Fin h → ℕ) (hk : ∀ i,0<k i) : SimpleGraph (Σ i,Vertex R k i) :=
  packetGraph (Vertex R k) (pieces H k) parent (fun i => pathFirst (hk i))

theorem graph_isTree {h : ℕ} {R : Type} [Finite R] (H : SimpleGraph R) (parent : Fin h → R)
    (k : Fin h → ℕ) (hk : ∀ i,0<k i) (hH : H.IsTree) :
    (graph H parent k hk).IsTree := by
  apply packetGraph_isTree
  intro i
  induction i using Fin.cases with
  | zero => exact hH
  | succ i => exact pathGraph_isTree _ (hk i)

/-- Close lengths yield a graceful labeling of the actual pendant graph.
Only local inward room is required of the core; its order is unrestricted. -/
theorem graceful_of_inward_room {h : ℕ} {R : Type} {H : SimpleGraph R}
    {a₀ b₀ : ℕ} (F₀ : AlphaIndexing H a₀ b₀) (parent : Fin h → R)
    (k : Fin h → ℕ) (hkpos : ∀ i,0<k i) (L Δ : ℕ)
    (hk : ∀ i,L≤k i ∧ k i≤L+Δ)
    (hlo : ∀ i,budget Δ≤ inwardIndex (F₀.vertex (parent i)))
    (hroom : ∀ i,inwardIndex (F₀.vertex (parent i))+budget Δ<(L/2+1)/2) :
    Graceful (graph H parent k hkpos) := by
  classical
  let side := fun i => (F₀.vertex (parent i)).isLeft
  obtain ⟨μ,e,hp,ht,ha,hb⟩ := exists_width_order k side L Δ hk
  let n := fun i => k (e i)
  let a := fun i : Fin h => leftWidth (n i) (i.val+1) (side (e i))
  let b := fun i : Fin h => rightWidth (n i) (i.val+1) (side (e i))
  let d := fun i : Fin h => natPrefix n h-natPrefix n (vacancyIndex i).val
  let T := fun i => inwardBoundary a b i (side (e i))
  have hab : ∀ i,a i+b i=n i := fun i => widths_add _ _ _
  have hT : ∀ i,T i≤d i+budget Δ ∧ d i≤T i+budget Δ := by
    intro i
    have hh := prefix_vacancy_bounds n a b μ Δ hab hp ht ha hb i
    have hfun : (fun j => a j+b j)=n := funext hab
    dsimp only at hh
    unfold T inwardBoundary
    rw [hfun]
    by_cases hi : i.val%2=0 <;> cases hs : side (e i) <;>
      simp only [hi,if_pos,if_neg,hs,if_false,if_true] at hh ⊢
    · exact hh.1
    · exact hh.2
    · exact hh.2
    · exact hh.1
  have hv : ∀ i,∃ v : ℕ,v<(n i/2+1)/2 ∧ v+d i=inwardIndex (F₀.vertex (parent (e i)))+T i := by
    intro i
    apply exists_inward_margin (budget Δ) _ _ _ _ (hlo (e i)) _ (hT i).1 (hT i).2
    exact (hroom (e i)).trans_le (Nat.div_le_div_right (Nat.add_le_add_right (Nat.div_le_div_right (hk (e i)).1) 1))
  choose v hv he using hv
  have hlocal := fun i => exists_path_endpoint (n i) (v i)
    (tipLow (i.val+1) (side (e i))) (decide (i.val%2=0)) (hv i)
  choose hn F hs hw hi using hlocal
  let allF : ∀ j,AlphaIndexing (pieces H n j) (Fin.cases a₀ a j) (Fin.cases b₀ b j) :=
    Fin.cases F₀ F
  have hgr : Graceful (graph H (fun i => parent (e i)) n hn) := by
    refine ⟨(∑ j,(Fin.cases a₀ a j+Fin.cases b₀ b j))-1,⟨?_⟩⟩
    apply gracefulPacking allF (fun i => parent (e i)) (fun i => pathFirst (hn i)) (vacancyPerm h)
    intro i
    have horders : (fun j => Fin.cases a₀ a j+Fin.cases b₀ b j)=Fin.cases (a₀+b₀) n := by
      funext j
      induction j using Fin.cases with
      | zero => rfl
      | succ j => exact hab j
    rw [horders,innerOrder_extend]
    apply inward_port_distance a b a₀ b₀ allF _ i _ (v i) (d i) (hs i) _ _ (he i)
    · change v i < indexedClassSize ((F i).vertex (pathFirst (hn i)))
      rw [hw i]; have := hv i; omega
    · change classIndex ((F i).vertex (pathFirst (hn i)))=
        if i.val%2=0 then v i else indexedClassSize ((F i).vertex (pathFirst (hn i)))-1-v i
      rw [hi i,hw i]; simp
  let D : ∀ j,pieces H n j ≃g pieces H k (packetIndexPerm e j) :=
    Fin.cases SimpleGraph.Iso.refl (fun _ => SimpleGraph.Iso.refl)
  let E := (packetCongrIso D (fun i => parent (e i))
    (fun i => pathFirst (hn i))).trans (packetReindexIso (Vertex R k) (pieces H k) parent
    (fun i => pathFirst (hkpos i)) e)
  exact (graceful_iso_iff E).mp hgr

/-- The class-index inward distance is precisely the ordinary alpha inward
coordinate, on both sides of the cut. -/
theorem inwardIndex_toAlphaIndexing {R : Type*} {H : SimpleGraph R} {m : ℕ}
    (F : AlphaLabeling H m) (v : R) :
    inwardIndex (F.toAlphaIndexing.vertex v)=F.inward v := by
  have ho := F.toAlphaIndexing_outward v
  have hr := F.indexVertex_rank v
  have hc := F.cut_le
  have hv := (F.label v).isLt
  change inwardIndex (F.indexVertex v)=_
  change classIndex (F.indexVertex v)=_ at ho
  unfold inwardIndex AlphaLabeling.inward
  rw [ho]
  congr 2
  cases hi : F.indexVertex v with
  | inl x =>
    rw [hi,classRank_inl] at hr
    have hx := x.isLt
    simp only [indexedClassSize,Sum.elim_inl]
    unfold AlphaLabeling.classSize
    rw [if_pos (by omega)]
  | inr x =>
    rw [hi,classRank_inr] at hr
    have hx := x.isLt
    simp only [indexedClassSize,Sum.elim_inr]
    unfold AlphaLabeling.classSize
    rw [if_neg (by omega)]

/-- Ordinary alpha-labeling form of simultaneous close-path insertion. -/
theorem graceful_of_alpha_inward_room {h : ℕ} {R : Type} {H : SimpleGraph R}
    {m : ℕ} (F : AlphaLabeling H m) (parent : Fin h → R)
    (k : Fin h → ℕ) (hkpos : ∀ i,0<k i) (L Δ : ℕ)
    (hk : ∀ i,L≤k i ∧ k i≤L+Δ)
    (hlo : ∀ i,budget Δ≤F.inward (parent i))
    (hroom : ∀ i,F.inward (parent i)+budget Δ<(L/2+1)/2) :
    Graceful (graph H parent k hkpos) :=
  graceful_of_inward_room F.toAlphaIndexing parent k hkpos L Δ hk
    (by simpa only [inwardIndex_toAlphaIndexing] using hlo)
    (by simpa only [inwardIndex_toAlphaIndexing] using hroom)
end ExactPath.ClosePendant
