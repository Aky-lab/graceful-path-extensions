import ExactPath.IndexLabeling
import Mathlib.Algebra.BigOperators.Fin

namespace ExactPath.NestedPacket

open scoped BigOperators

/-- Total width of blocks before a depth. -/
def blockPrefix {h : ℕ} (a : Fin h → ℕ) (i : Fin h) : ℕ :=
  ∑ j : Fin i.val, a (Fin.castLE i.isLt.le j)

 theorem prefix_eq_filter {h : ℕ} (a : Fin h → ℕ) (i : Fin h) :
    blockPrefix a i = ∑ j ∈ Finset.univ.filter (fun j : Fin h => j < i), a j := by
  apply Finset.sum_bij (fun j _ => Fin.castLE i.isLt.le j)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact j.isLt
  · intro j hj k hk heq
    have hv := congrArg (fun z : Fin h => z.val) heq
    exact Fin.ext hv
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, rfl⟩
  · intros; rfl

/-- Low blocks run from shallow to deep; high blocks run in the opposite order.
The local high indices are reflected, exactly as in an alpha indexing. -/
def rank {h : ℕ} (a b : Fin h → ℕ) :
    (Σ i, Fin (a i) ⊕ Fin (b i)) ≃ Fin ((∑ i, a i) + ∑ i, b i) :=
  (Equiv.sigmaSumDistrib _ _).trans
    ((finSigmaFinEquiv.sumCongr finSigmaFinEquiv).trans
      (classRankEquiv _ _))

@[simp] theorem rank_low {h : ℕ} (a b : Fin h → ℕ) (i : Fin h) (x : Fin (a i)) :
    (rank a b ⟨i, .inl x⟩).val = blockPrefix a i + x.val := by
  change (finSigmaFinEquiv ⟨i, x⟩).val = _
  exact finSigmaFinEquiv_apply _

@[simp] theorem rank_high {h : ℕ} (a b : Fin h → ℕ) (i : Fin h) (x : Fin (b i)) :
    (rank a b ⟨i, .inr x⟩).val =
      ((∑ j, a j) + ∑ j, b j) - 1 - (blockPrefix b i + x.val) := by
  change (classRankEquiv _ _ (.inr (finSigmaFinEquiv ⟨i, x⟩))).val = _
  rw [classRank_inr, finSigmaFinEquiv_apply]
  rfl

 theorem prefix_add {h : ℕ} (a b : Fin h → ℕ) (i : Fin h) :
    blockPrefix (fun j => a j + b j) i = blockPrefix a i + blockPrefix b i := by
  simp [blockPrefix, Finset.sum_add_distrib]

/-- The gap between a piece's two blocks is exactly the total order of deeper pieces. -/
def innerOrder {h : ℕ} (n : Fin h → ℕ) (i : Fin h) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin h => i < j), n j

 theorem total_partition {h : ℕ} (n : Fin h → ℕ) (i : Fin h) :
    (∑ j, n j) = blockPrefix n i + n i + innerOrder n i := by
  rw [prefix_eq_filter]
  unfold innerOrder
  have H := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j < i) n
  have H' := Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun j : Fin h => ¬ j < i)) (fun j => j = i) n
  have heq : (Finset.univ.filter (fun j : Fin h => ¬ j < i)).filter (fun j => j = i) = {i} := by
    ext j; simp; omega
  have hgt : (Finset.univ.filter (fun j : Fin h => ¬ j < i)).filter (fun j => ¬ j = i) =
      Finset.univ.filter (fun j => i < j) := by
    ext j; simp; omega
  rw [heq, hgt, Finset.sum_singleton] at H'
  omega

 theorem rank_cross_distance {h : ℕ} (a b : Fin h → ℕ) (i : Fin h)
    (x : Fin (a i)) (y : Fin (b i)) :
    Nat.dist (rank a b ⟨i, .inl x⟩).val (rank a b ⟨i, .inr y⟩).val =
      innerOrder (fun j => a j + b j) i + (a i + b i - 1 - (x.val + y.val)) := by
  rw [rank_low, rank_high]
  have H := total_partition (fun j => a j + b j) i
  rw [Finset.sum_add_distrib, prefix_add] at H
  have hx := x.isLt
  have hy := y.isLt
  unfold Nat.dist
  omega

/-- Every original vertex identity is retained by the nested numbering. -/
def vertexRank {h : ℕ} {V : Fin h → Type*} {G : ∀ i, SimpleGraph (V i)}
    {a b : Fin h → ℕ} (f : ∀ i, AlphaIndexing (G i) (a i) (b i)) :
    (Σ i, V i) ≃ Fin ((∑ i, a i) + ∑ i, b i) :=
  (Equiv.sigmaCongrRight fun i => (f i).vertex).trans (rank a b)

 theorem internal_length {h : ℕ} {V : Fin h → Type*} {G : ∀ i, SimpleGraph (V i)}
    {a b : Fin h → ℕ} (f : ∀ i, AlphaIndexing (G i) (a i) (b i))
    (i : Fin h) (e : (G i).edgeSet) :
    edgeLength (fun x => (vertexRank f ⟨i, x⟩).val) e.val =
      innerOrder (fun j => a j + b j) i + ((f i).toAlphaLabeling.colors e).val + 1 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hadj : (G i).Adj x y := by simpa using he
    have hc := (f i).cross hadj
    have hs := (f i).edge_sum ⟨s(x,y), he⟩
    have hb := ((f i).colors ⟨s(x,y), he⟩).isLt
    simp only [edgeSum_mk] at hs
    change Nat.dist (rank a b ⟨i, (f i).vertex x⟩).val
      (rank a b ⟨i, (f i).vertex y⟩).val = _
    change _ = innerOrder _ i + (Fin.revPerm ((f i).colors ⟨s(x,y), he⟩)).val + 1
    simp only [Fin.revPerm_apply, Fin.val_rev]
    cases hx : (f i).vertex x with
    | inl u =>
      cases hy : (f i).vertex y with
      | inl v => simp [hx, hy] at hc
      | inr v =>
        rw [rank_cross_distance]
        simp [hx, hy, classIndex] at hs
        omega
    | inr u =>
      cases hy : (f i).vertex y with
      | inl v =>
        rw [Nat.dist_comm, rank_cross_distance]
        simp [hx, hy, classIndex] at hs
        omega
      | inr v => simp [hx, hy] at hc

/-- The shifted interval is exact, with unique original edge identities. Empty
intervals for singleton pieces need no special convention. -/
 theorem internal_palette {h : ℕ} {V : Fin h → Type*} {G : ∀ i, SimpleGraph (V i)}
    {a b : Fin h → ℕ} (f : ∀ i, AlphaIndexing (G i) (a i) (b i))
    (i : Fin h) (c : Fin (a i + b i - 1)) :
    ∃! e : (G i).edgeSet,
      edgeLength (fun x => (vertexRank f ⟨i, x⟩).val) e.val =
        innerOrder (fun j => a j + b j) i + c.val + 1 := by
  refine ⟨(f i).toAlphaLabeling.colors.symm c, ?_, ?_⟩
  · dsimp only
    rw [internal_length, Equiv.apply_symm_apply]
  · intro e he
    apply (f i).toAlphaLabeling.colors.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    rw [internal_length] at he
    omega

end ExactPath.NestedPacket
