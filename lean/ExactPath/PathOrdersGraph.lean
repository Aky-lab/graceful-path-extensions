import ExactPath.PathOrders
import ExactPath.IndexLabeling
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-! # Actual path graphs from numeric alpha orders

All graph edges retain their identities. The edge-position equivalence below
enumerates the actual unordered consecutive pairs of `SimpleGraph.pathGraph`.
-/
namespace ExactPath

/-- Split path positions into the even and odd positions. -/
def pathPositionEquiv (a b : ℕ) (hab : a=b ∨ a=b+1) :
    Fin (a+b) ≃ (Fin a ⊕ Fin b) where
  toFun i := if h : i.val % 2 = 0 then
    .inl ⟨i.val/2, by have := i.isLt; rcases hab with hab | hab <;> omega⟩
    else .inr ⟨i.val/2, by have := i.isLt; rcases hab with hab | hab <;> omega⟩
  invFun j := match j with
    | .inl j => ⟨2*j.val, by have := j.isLt; rcases hab with hab | hab <;> omega⟩
    | .inr j => ⟨2*j.val+1, by have := j.isLt; rcases hab with hab | hab <;> omega⟩
  left_inv i := by
    dsimp
    split_ifs <;> apply Fin.ext <;> dsimp <;> omega
  right_inv j := by
    cases j with
    | inl j =>
      simp only [show (2*j.val)%2=0 by omega, dite_true]
      congr 1
      apply Fin.ext
      dsimp
      omega
    | inr j =>
      simp only [show ¬ (2*j.val+1)%2=0 by omega, dite_false]
      congr 1
      apply Fin.ext
      dsimp
      omega

/-- The actual edge between positions `j` and `j+1`. -/
def pathEdgeAt {n : ℕ} (j : Fin (n-1)) : (SimpleGraph.pathGraph n).edgeSet :=
  ⟨s(⟨j.val, by have := j.isLt; omega⟩,
      ⟨j.val+1, by have := j.isLt; omega⟩), by
    simp [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]⟩

theorem pathEdgeAt_injective (n : ℕ) :
    Function.Injective (@pathEdgeAt n) := by
  intro i j h
  have hm := congrArg
    (Sym2.lift ⟨fun x y : Fin n => min x.val y.val,
      fun x y => Nat.min_comm x.val y.val⟩) (congrArg Subtype.val h)
  apply Fin.ext
  simpa [pathEdgeAt, Nat.min_eq_left (Nat.le_succ _)] using hm

theorem pathEdgeAt_surjective (n : ℕ) :
    Function.Surjective (@pathEdgeAt n) := by
  intro e
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hxy : (SimpleGraph.pathGraph n).Adj x y := by simpa using he
    rcases SimpleGraph.pathGraph_adj.mp hxy with hxy | hyx
    · refine ⟨⟨x.val, by have := y.isLt; omega⟩, ?_⟩
      apply Subtype.ext
      simp only [pathEdgeAt]
      congr 2
    · refine ⟨⟨y.val, by have := x.isLt; omega⟩, ?_⟩
      apply Subtype.ext
      simp only [pathEdgeAt]
      rw [Sym2.eq_swap]
      congr 2

/-- An equivalence from actual path edges to their consecutive-pair positions. -/
noncomputable def pathEdgeEquiv (n : ℕ) :
    (SimpleGraph.pathGraph n).edgeSet ≃ Fin (n-1) :=
  (Equiv.ofBijective (@pathEdgeAt n)
    ⟨pathEdgeAt_injective n, pathEdgeAt_surjective n⟩).symm

@[simp] theorem pathEdgeEquiv_edgeAt {n : ℕ} (j : Fin (n-1)) :
    pathEdgeEquiv n (pathEdgeAt j) = j :=
  Equiv.symm_apply_apply _ j

namespace IsAlphaPathOrder

variable {a b : ℕ} {f : ℕ → ℕ}

/-- The actual vertex equivalence induced by a numeric alpha order. -/
noncomputable def vertexEquiv (h : IsAlphaPathOrder a b f) :
    Fin (a+b) ≃ (Fin a ⊕ Fin b) :=
  (pathPositionEquiv a b h.balanced).trans
    (Equiv.sumCongr h.low.equiv h.high.equiv)

theorem vertexEquiv_index (h : IsAlphaPathOrder a b f) (i : Fin (a+b)) :
    classIndex (h.vertexEquiv i) = f i.val := by
  simp only [vertexEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, pathPositionEquiv, Equiv.coe_fn_mk]
  split_ifs with hi
  · simp only [Sum.map_inl, classIndex, Sum.elim_inl, RangePerm.equiv_apply]
    congr 1; omega
  · simp only [Sum.map_inr, classIndex, Sum.elim_inr, RangePerm.equiv_apply]
    congr 1; omega

theorem vertexEquiv_isLeft (h : IsAlphaPathOrder a b f) (i : Fin (a+b)) :
    (h.vertexEquiv i).isLeft = decide (i.val % 2 = 0) := by
  simp only [vertexEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, pathPositionEquiv, Equiv.coe_fn_mk]
  split_ifs with hi <;> simp [hi]

/-- A numeric path order gives an alpha indexing of the actual path graph. -/
noncomputable def toAlphaIndexing (h : IsAlphaPathOrder a b f) (hn : 0<a+b) :
    AlphaIndexing (SimpleGraph.pathGraph (a+b)) a b where
  nonempty := hn
  vertex := h.vertexEquiv
  colors := (pathEdgeEquiv (a+b)).trans h.sums.equiv
  cross {x y} hxy := by
    rw [h.vertexEquiv_isLeft, h.vertexEquiv_isLeft]
    rcases SimpleGraph.pathGraph_adj.mp hxy with hxy | hyx
    all_goals
      have hpar : (x.val % 2 = 0) ↔ ¬ (y.val % 2 = 0) := by omega
      by_cases hx : x.val % 2 = 0
      · have hy : ¬ y.val % 2 = 0 := hpar.mp hx
        simp [hx, hy]
      · have hy : y.val % 2 = 0 := by omega
        simp [hx, hy]
  edge_sum e := by
    obtain ⟨j, rfl⟩ := pathEdgeAt_surjective (a+b) e
    simp only [Equiv.trans_apply, pathEdgeEquiv_edgeAt, RangePerm.equiv_apply]
    change edgeSum (fun x => classIndex (h.vertexEquiv x))
      s(⟨j.val, _⟩, ⟨j.val+1, _⟩) = f j.val + f (j.val+1)
    simp only [edgeSum_mk, h.vertexEquiv_index]

@[simp] theorem toAlphaIndexing_index (h : IsAlphaPathOrder a b f) (hn : 0<a+b)
    (i : Fin (a+b)) : classIndex ((h.toAlphaIndexing hn).vertex i) = f i.val :=
  h.vertexEquiv_index i

@[simp] theorem toAlphaIndexing_isLeft (h : IsAlphaPathOrder a b f) (hn : 0<a+b)
    (i : Fin (a+b)) :
    ((h.toAlphaIndexing hn).vertex i).isLeft = decide (i.val % 2 = 0) :=
  h.vertexEquiv_isLeft i

end IsAlphaPathOrder
/-- The literal first vertex of a nonempty path graph. -/
def pathFirst {n : ℕ} (hn : 0<n) : Fin n := ⟨0, hn⟩

/-- The literal last vertex of a nonempty path graph. -/
def pathLast {n : ℕ} (hn : 0<n) : Fin n := ⟨n-1, by omega⟩

theorem AllowedPathEndpoint.pos {n e : ℕ} (he : AllowedPathEndpoint n e) : 0<n := by
  obtain ⟨he, _⟩ := he
  omega

/-- Cattell's endpoint-existence conclusion on the actual path graph, in
class-index form. The final endpoint has the complementary index. -/
theorem exists_alpha_indexing_path (n e : ℕ) (he : AllowedPathEndpoint n e) :
    ∃ F : AlphaIndexing (SimpleGraph.pathGraph n) ((n+1)/2) (n/2),
      classIndex (F.vertex (pathFirst he.pos)) = e ∧
      classIndex (F.vertex (pathLast he.pos)) = (n+1)/2-1-e ∧
      (F.vertex (pathFirst he.pos)).isLeft = true ∧
      (F.vertex (pathLast he.pos)).isLeft = decide (n%2=1) := by
  obtain ⟨f, hf, hfirst, hlast⟩ := exists_alpha_path_order n e he
  have hsize : (n+1)/2+n/2=n := by omega
  have hn : 0<(n+1)/2+n/2 := by rw [hsize]; exact he.pos
  have hmain : ∀ hn : 0<(n+1)/2+n/2, ∃ F : AlphaIndexing
      (SimpleGraph.pathGraph ((n+1)/2+n/2)) ((n+1)/2) (n/2),
      classIndex (F.vertex (pathFirst hn)) = e ∧
      classIndex (F.vertex (pathLast hn)) = (n+1)/2-1-e ∧
      (F.vertex (pathFirst hn)).isLeft = true ∧
      (F.vertex (pathLast hn)).isLeft = decide (n%2=1) := by
    intro hn
    refine ⟨hf.toAlphaIndexing hn, ?_, ?_, ?_, ?_⟩
    · simpa only [IsAlphaPathOrder.toAlphaIndexing_index, pathFirst] using hfirst
    · simpa only [IsAlphaPathOrder.toAlphaIndexing_index, pathLast, hsize] using hlast
    · simp [IsAlphaPathOrder.toAlphaIndexing_isLeft, pathFirst]
    · simp only [IsAlphaPathOrder.toAlphaIndexing_isLeft, pathLast, hsize]
      congr 1
      have := he.pos
      apply propext
      omega
  rw [hsize] at hmain
  exact hmain he.pos

/-- The endpoint theorem in ordinary graceful-label ranks. For even order
`2*b`, the ranks are `e` and `b+e`. For odd order `2*b+1`, they are `e`
and `b-e`. The singleton is included. -/
theorem exists_alpha_labeling_path (n e : ℕ) (he : AllowedPathEndpoint n e) :
    ∃ F : AlphaLabeling (SimpleGraph.pathGraph n) (n-1),
      F.cut = (n+1)/2 ∧
      (F.label (pathFirst he.pos)).val = e ∧
      (F.label (pathLast he.pos)).val =
        if n%2=0 then n/2+e else (n+1)/2-1-e := by
  obtain ⟨I, hfirst, hlast, hcfirst, hclast⟩ := exists_alpha_indexing_path n e he
  have hsize : (n+1)/2+n/2=n := by omega
  have hrfirst : (I.rankEquiv (pathFirst he.pos)).val = e := by
    rw [AlphaIndexing.rankEquiv_val]
    cases hv : I.vertex (pathFirst he.pos) with
    | inl j =>
      simp only [classRank_inl]
      simpa [hv, classIndex] using hfirst
    | inr j => simp [hv] at hcfirst
  have hrlast : (I.rankEquiv (pathLast he.pos)).val =
      if n%2=0 then n/2+e else (n+1)/2-1-e := by
    rw [AlphaIndexing.rankEquiv_val]
    cases hv : I.vertex (pathLast he.pos) with
    | inl j =>
      have hn : n%2=1 := by simpa [hv] using hclast.symm
      simp only [classRank_inl, show ¬ n%2=0 by omega, if_false]
      simpa [hv, classIndex] using hlast
    | inr j =>
      have hn : ¬ n%2=1 := by simpa [hv] using hclast.symm
      have hidx : j.val=(n+1)/2-1-e := by simpa [hv, classIndex] using hlast
      simp only [classRank_inr, show n%2=0 by omega, if_true]
      have herange := he.1
      omega
  have hmain : ∃ F : AlphaLabeling (SimpleGraph.pathGraph n)
      ((n+1)/2+n/2-1), F.cut=(n+1)/2 ∧
      (F.label (pathFirst he.pos)).val=e ∧
      (F.label (pathLast he.pos)).val=
        if n%2=0 then n/2+e else (n+1)/2-1-e := by
    exact ⟨I.toAlphaLabeling, rfl, hrfirst, hrlast⟩
  rw [hsize] at hmain
  exact hmain

/-- The nonempty graph used above is an actual tree. -/
theorem pathGraph_isTree (n : ℕ) (hn : 0<n) : (SimpleGraph.pathGraph n).IsTree := by
  letI : Nonempty (Fin n) := ⟨pathFirst hn⟩
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨⟨SimpleGraph.pathGraph_preconnected n⟩, ?_⟩
  rw [Nat.card_congr (pathEdgeEquiv n)]
  simp only [Nat.card_fin]
  omega

/-- The first vertex of a nonsingleton path has degree one. -/
theorem pathFirst_degree (n : ℕ) (hn : 1<n)
    [Fintype ((SimpleGraph.pathGraph n).neighborSet (pathFirst (show 0<n by omega)))] :
    (SimpleGraph.pathGraph n).degree (pathFirst (show 0<n by omega)) = 1 := by
  classical
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
  refine ⟨⟨1, hn⟩, ?_, ?_⟩
  · exact SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
  · intro y hy
    apply Fin.ext
    rcases SimpleGraph.pathGraph_adj.mp hy with hy | hy <;> simp only [pathFirst] at hy
    all_goals dsimp; omega

/-- The last vertex of a nonsingleton path has degree one. -/
theorem pathLast_degree (n : ℕ) (hn : 1<n)
    [Fintype ((SimpleGraph.pathGraph n).neighborSet (pathLast (show 0<n by omega)))] :
    (SimpleGraph.pathGraph n).degree (pathLast (show 0<n by omega)) = 1 := by
  classical
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
  refine ⟨⟨n-2, by omega⟩, ?_, ?_⟩
  · apply SimpleGraph.pathGraph_adj.mpr
    right
    simp only [pathLast]
    omega
  · intro y hy
    apply Fin.ext
    have := y.isLt
    rcases SimpleGraph.pathGraph_adj.mp hy with hy | hy <;> simp only [pathLast] at hy
    all_goals dsimp; omega

/-- Even-order endpoint ranks, with no modular side condition. -/
theorem exists_even_alpha_labeling_path (b e : ℕ) (he : e<b) :
    ∃ F : AlphaLabeling (SimpleGraph.pathGraph (2*b)) (2*b-1),
      F.cut=b ∧
      (F.label (pathFirst (show 0<2*b by omega))).val=e ∧
      (F.label (pathLast (show 0<2*b by omega))).val=b+e := by
  have hallowed : AllowedPathEndpoint (2*b) e := by
    constructor
    · omega
    · right; omega
  simpa only [show (2*b+1)/2=b by omega, show (2*b)%2=0 by omega,
    show (2*b)/2=b by omega, if_true] using exists_alpha_labeling_path (2*b) e hallowed

/-- Odd-order endpoint ranks, including the singleton. -/
theorem exists_odd_alpha_labeling_path (b e : ℕ) (he : e≤b)
    (hcentral : b=0 ∨ b≠2*e) :
    ∃ F : AlphaLabeling (SimpleGraph.pathGraph (2*b+1)) (2*b),
      F.cut=b+1 ∧
      (F.label (pathFirst (show 0<2*b+1 by omega))).val=e ∧
      (F.label (pathLast (show 0<2*b+1 by omega))).val=b-e := by
  have hallowed : AllowedPathEndpoint (2*b+1) e := by
    constructor
    · omega
    · omega
  simpa only [show (2*b+1+1)/2=b+1 by omega,
    show (2*b+1-1)=2*b by omega, show ¬ (2*b+1)%2=0 by omega,
    if_false, Nat.add_sub_cancel] using exists_alpha_labeling_path (2*b+1) e hallowed

end ExactPath
