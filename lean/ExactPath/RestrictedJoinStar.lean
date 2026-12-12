import ExactPath.RestrictedJoinObstruction

namespace ExactPath.RestrictedStar

/-- `k` subdivided arms and `d` ordinary leaves, all at one center. -/
inductive Vertex (k d : ℕ)
  | center : Vertex k d
  | middle : Fin k → Vertex k d
  | tip : Fin k → Vertex k d
  | leaf : Fin d → Vertex k d
  deriving DecidableEq, Fintype

open Vertex

def Adj {k d : ℕ} : Vertex k d → Vertex k d → Prop
  | center, middle _ => True
  | middle _, center => True
  | center, leaf _ => True
  | leaf _, center => True
  | middle i, tip j => i = j
  | tip i, middle j => i = j
  | _, _ => False

def graph (k d : ℕ) : SimpleGraph (Vertex k d) where
  Adj := Adj
  symm := by intro a b; cases a <;> cases b <;> simp [Adj,eq_comm]
  loopless := ⟨by intro a; cases a <;> simp [Adj]⟩

@[simp] theorem graph_adj {k d : ℕ} (a b : Vertex k d) : (graph k d).Adj a b ↔ Adj a b := Iff.rfl

theorem matching (k d : ℕ) : MatchingAwayFrom (graph k d) center := by
  intro a b c ha hab hac hb hc
  cases a <;> cases b <;> cases c <;> simp_all [Adj]

def arms (k d : ℕ) : AlphaLabeling.Arms (graph k d) center k where
  middle := middle
  tip := tip
  spoke _ := trivial
  outer _ := rfl
  tips_injective := fun _ _ h => Vertex.tip.inj h
  tip_ne_center _ := by simp

/-- The actual subdivided star, including any number of additional direct leaves,
is outside the restricted recursion as soon as it has four long arms. -/
theorem not_constructible (k d : ℕ) (hk : 4 ≤ k) : ¬RestrictedConstructible (graph k d) :=
  not_restrictedConstructible_of_four_arms center (matching k d) ((arms k d).take hk)

/-- Center zero obstruction with arbitrary extra ordinary leaves. -/
theorem center_zero_not_constructible {k d n : ℕ} (hk : 3 ≤ k)
    (f : GracefulLabeling (graph k d) n) (hc : (f.label center).val = 0) :
    ¬RestrictedJoin (graph k d) f := by
  intro h
  exact (h.no_extreme center (matching k d) ((arms k d).take hk)).1 hc

/-- In every actual graceful order, the center is within one position of an end. -/
theorem center_rank {k d n : ℕ} (f : GracefulLabeling (graph k d) n) :
    (f.label center).val ≤ 1 ∨ n ≤ (f.label center).val+1 :=
  f.matching_center_rank center (matching k d)

/-- Pure `S_k`, as named in the note, is the special case with no direct leaves. -/
abbrev S (k : ℕ) := graph k 0

theorem S_not_constructible (k : ℕ) (hk : 4 ≤ k) : ¬RestrictedConstructible (S k) :=
  not_constructible k 0 hk

end ExactPath.RestrictedStar
