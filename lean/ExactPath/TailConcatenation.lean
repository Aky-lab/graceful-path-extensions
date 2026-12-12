import ExactPath.TailGraph

namespace ExactPath
universe u
variable {V : Type u}

/-- Concatenating two actual pendant paths preserves every original vertex. -/
def pendantConcatEquiv (V : Type u) (l k : ℕ) :
    (V ⊕ Fin l) ⊕ Fin k ≃ V ⊕ Fin (l+k) :=
  (Equiv.sumAssoc V (Fin l) (Fin k)).trans
    (Equiv.sumCongr (Equiv.refl V) finSumFinEquiv)

@[simp] theorem pendantConcatEquiv_old (l k : ℕ) (v : V) :
    pendantConcatEquiv V l k (.inl (.inl v)) = .inl v := rfl
@[simp] theorem pendantConcatEquiv_first (l k : ℕ) (i : Fin l) :
    pendantConcatEquiv V l k (.inl (.inr i)) = .inr (i.castAdd k) := rfl
@[simp] theorem pendantConcatEquiv_second (l k : ℕ) (j : Fin k) :
    pendantConcatEquiv V l k (.inr j) = .inr (j.natAdd l) := rfl

/-- No graph quotient or unspecified path is involved in concatenation. -/
def pendantConcatIso (G : SimpleGraph V) (r : V) (l k : ℕ) (hl : 0<l) :
    pendantGraph (pendantGraph G r l) (pendantTip l hl) k ≃g
      pendantGraph G r (l+k) where
  toEquiv := pendantConcatEquiv V l k
  map_rel_iff' := by
    intro a b
    cases a with
    | inl a => cases a with
      | inl a => cases b with
        | inl b => cases b <;> simp [pendantConcatEquiv, pendantGraph, pendantTip]
        | inr b => simp [pendantConcatEquiv, pendantGraph, pendantTip]; omega
      | inr a => cases b with
        | inl b => cases b with
          | inl b => simp [pendantConcatEquiv, pendantGraph, pendantTip]
          | inr b => simp [pendantConcatEquiv, pendantGraph, SimpleGraph.pathGraph_adj]
        | inr b =>
          simp [pendantConcatEquiv, pendantGraph, pendantTip, pathLast,
            SimpleGraph.pathGraph_adj, Fin.ext_iff]
          have := a.isLt
          omega
    | inr a => cases b with
      | inl b => cases b with
        | inl b => simp [pendantConcatEquiv, pendantGraph, pendantTip]; omega
        | inr b =>
          simp [pendantConcatEquiv, pendantGraph, pendantTip, pathLast,
            SimpleGraph.pathGraph_adj, Fin.ext_iff]
          have := b.isLt
          omega
      | inr b => simp [pendantConcatEquiv, pendantGraph, SimpleGraph.pathGraph_adj]; omega

@[simp] theorem pendantConcatIso_tip (G : SimpleGraph V) (r : V)
    (l k : ℕ) (hl : 0<l) (hk : 0<k) :
    pendantConcatIso G r l k hl (pendantTip k hk) = pendantTip (l+k) (by omega) := by
  apply congrArg Sum.inr
  apply Fin.ext
  dsimp [pendantConcatIso, pendantConcatEquiv, pendantTip, pathLast]
  omega

end ExactPath
