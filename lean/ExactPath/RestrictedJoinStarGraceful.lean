import ExactPath.RestrictedJoinStarEdges

namespace ExactPath.RestrictedStar
open Vertex

/-- An explicit graceful vertex order: center zero, even spokes, reversed odd tips. -/
def rank (k : ℕ) : Vertex k 0 → Fin (2*k+1)
  | center => ⟨0,by omega⟩
  | middle i => ⟨2*i.val+2,by have := i.isLt; omega⟩
  | tip i => ⟨2*k-2*i.val-1,by have := i.isLt; omega⟩
  | leaf i => i.elim0

theorem rank_injective (k : ℕ) : Function.Injective (rank k) := by
  intro a b hab
  have hh := congrArg Fin.val hab
  cases a with
  | center =>
    cases b with
    | center => rfl
    | middle j => simp only [rank] at hh; omega
    | tip j => simp only [rank] at hh; have := j.isLt; omega
    | leaf j => exact j.elim0
  | middle i =>
    cases b with
    | center => simp only [rank] at hh; omega
    | middle j =>
      congr 1
      apply Fin.ext
      simp only [rank] at hh
      omega
    | tip j => simp only [rank] at hh; have := j.isLt; omega
    | leaf j => exact j.elim0
  | tip i =>
    cases b with
    | center => simp only [rank] at hh; have := i.isLt; omega
    | middle j => simp only [rank] at hh; have := i.isLt; omega
    | tip j =>
      congr 1
      apply Fin.ext
      simp only [rank] at hh
      have := i.isLt
      have := j.isLt
      omega
    | leaf j => exact j.elim0
  | leaf i => exact i.elim0

noncomputable def order (k : ℕ) : Vertex k 0 ≃ Fin (2*k+1) :=
  Equiv.ofBijective (rank k) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨rank_injective k,by simp⟩)

/-- Even spoke colors and odd matching-edge colors are all distinct. -/
theorem lengths_injective (k : ℕ) :
    Function.Injective (fun e : (S k).edgeSet =>
      edgeLength (fun v => (order k v).val) e.val) := by
  intro a b hab
  obtain ⟨a,rfl⟩ := edge_surjective k 0 a
  obtain ⟨b,rfl⟩ := edge_surjective k 0 b
  apply congrArg (edge k 0)
  rcases a with a | a | a <;> rcases b with b | b | b
  · congr 1
    apply Fin.ext
    change Nat.dist 0 (2*a.val+2) = Nat.dist 0 (2*b.val+2) at hab
    simp only [Nat.dist_zero_left] at hab
    omega
  · change Nat.dist 0 (2*a.val+2) = Nat.dist (2*b.val+2) (2*k-2*b.val-1) at hab
    simp only [Nat.dist] at hab
    have := b.isLt
    omega
  · exact b.elim0
  · change Nat.dist (2*a.val+2) (2*k-2*a.val-1) = Nat.dist 0 (2*b.val+2) at hab
    simp only [Nat.dist] at hab
    have := a.isLt
    omega
  · congr 2
    apply Fin.ext
    change Nat.dist (2*a.val+2) (2*k-2*a.val-1) =
      Nat.dist (2*b.val+2) (2*k-2*b.val-1) at hab
    simp only [Nat.dist] at hab
    have := a.isLt
    have := b.isLt
    omega
  · exact b.elim0
  · exact a.elim0
  · exact a.elim0
  · exact a.elim0

/-- These excluded graphs are themselves graceful; the obstruction is to the
restricted recursion, not to graceful labeling. -/
noncomputable def gracefulLabeling (k : ℕ) : GracefulLabeling (S k) (2*k) :=
  ((isGracefulOrder_iff_length_injective (order k)
    (by simpa using card_edges k 0)).mpr (lengths_injective k)).choose

@[simp] theorem gracefulLabeling_order (k : ℕ) : (gracefulLabeling k).label = order k :=
  ((isGracefulOrder_iff_length_injective (order k)
    (by simpa using card_edges k 0)).mpr (lengths_injective k)).choose_spec

@[simp] theorem gracefulLabeling_center (k : ℕ) :
    ((gracefulLabeling k).label center).val = 0 := by rw [gracefulLabeling_order]; rfl

theorem graceful (k : ℕ) : Graceful (S k) := ⟨2*k,⟨gracefulLabeling k⟩⟩

theorem graceful_but_not_constructible (k : ℕ) (hk : 4 ≤ k) :
    (S k).IsTree ∧ Graceful (S k) ∧ ¬RestrictedConstructible (S k) :=
  ⟨isTree k 0,graceful k,S_not_constructible k hk⟩

end ExactPath.RestrictedStar
