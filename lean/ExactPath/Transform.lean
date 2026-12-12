import ExactPath.Basic
import Mathlib.Data.Fin.Rev

namespace ExactPath

universe u v

theorem edgeLength_map {V : Type u} {W : Type v} (f : W → ℕ)
    (g : V → W) (e : Sym2 V) :
    edgeLength f (e.map g) = edgeLength (f ∘ g) e := by
  induction e using Sym2.inductionOn with
  | _ x y => rfl

theorem edgeLength_complement {V : Type u} (f : V → ℕ) (n : ℕ)
    (hf : ∀ x, f x ≤ n) (e : Sym2 V) :
    edgeLength (fun x => n - f x) e = edgeLength f e := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [edgeLength_mk, Nat.dist]
    have := hf x
    have := hf y
    omega

@[simp] theorem rev_value {n : ℕ} (x : Fin (n + 1)) :
    (Fin.revPerm x).val = n - x.val := by
  simp [Fin.revPerm, Fin.rev]

namespace GracefulLabeling

variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ}

/-- Transport preserves the actual vertices and edge identities through a graph isomorphism. -/
def pullback (i : G ≃g H) (f : GracefulLabeling H n) : GracefulLabeling G n where
  label := i.toEquiv.trans f.label
  colors := i.mapEdgeSet.trans f.colors
  edge_length e := by
    have h := f.edge_length (i.mapEdgeSet e)
    change edgeLength ((fun x => (f.label x).val) ∘ (fun x => i x)) e.val = _
    rw [← edgeLength_map (fun x => (f.label x).val) (fun x => i x)]
    exact h

/-- Complement all ranks within the same literal palette. -/
def complement (f : GracefulLabeling G n) : GracefulLabeling G n where
  label := f.label.trans Fin.revPerm
  colors := f.colors
  edge_length e := by
    change edgeLength (fun x => (Fin.revPerm (f.label x)).val) e.val = _
    simp only [rev_value]
    rw [edgeLength_complement (fun x => (f.label x).val) n
      (fun x => by change (f.label x).val ≤ n; exact Nat.le_of_lt_succ (f.label x).isLt)]
    exact f.edge_length e

end GracefulLabeling

namespace AlphaLabeling

variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ}

def pullback (i : G ≃g H) (f : AlphaLabeling H n) : AlphaLabeling G n where
  toGracefulLabeling := f.toGracefulLabeling.pullback i
  cut := f.cut
  cut_le := f.cut_le
  cross _ _ h := f.cross (i.map_rel_iff.mpr h)

def complement (f : AlphaLabeling G n) : AlphaLabeling G n where
  toGracefulLabeling := f.toGracefulLabeling.complement
  cut := n + 1 - f.cut
  cut_le := Nat.sub_le _ _
  cross x y h := by
    have hx := (f.label x).isLt
    have hy := (f.label y).isLt
    have hc := f.cut_le
    change (↑(Fin.revPerm (f.label x)) < n + 1 - f.cut ∧
        n + 1 - f.cut ≤ ↑(Fin.revPerm (f.label y))) ∨
      (↑(Fin.revPerm (f.label y)) < n + 1 - f.cut ∧
        n + 1 - f.cut ≤ ↑(Fin.revPerm (f.label x)))
    simp only [rev_value]
    rcases f.cross h with hxy | hyx
    · right
      omega
    · left
      omega

end AlphaLabeling

theorem graceful_iso_iff {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (i : G ≃g H) :
    Graceful G ↔ Graceful H := by
  constructor
  · rintro ⟨n, ⟨f⟩⟩
    exact ⟨n, ⟨f.pullback i.symm⟩⟩
  · rintro ⟨n, ⟨f⟩⟩
    exact ⟨n, ⟨f.pullback i⟩⟩

theorem alpha_iso_iff {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (i : G ≃g H) :
    Alpha G ↔ Alpha H := by
  constructor
  · rintro ⟨n, ⟨f⟩⟩
    exact ⟨n, ⟨f.pullback i.symm⟩⟩
  · rintro ⟨n, ⟨f⟩⟩
    exact ⟨n, ⟨f.pullback i⟩⟩

end ExactPath
