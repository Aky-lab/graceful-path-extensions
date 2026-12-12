import ExactPath.DecoratedContractionTerminal

namespace ExactPath.DecoratedSparse

/-- Place the old path seed at the right end and reverse its attached tail.
Thus the far tip is the incoming zero coordinate. -/
def pathCompoundEquiv (s t : ℕ) : Fin s ⊕ Fin t ≃ Fin (t+s) :=
  (Equiv.sumComm (Fin s) (Fin t)).trans
    ((Equiv.sumCongr Fin.revPerm (Equiv.refl _)).trans finSumFinEquiv)

@[simp] theorem pathCompoundEquiv_old (s t : ℕ) (i : Fin s) :
    pathCompoundEquiv s t (.inl i)=i.natAdd t := rfl
@[simp] theorem pathCompoundEquiv_tail (s t : ℕ) (i : Fin t) :
    pathCompoundEquiv s t (.inr i)=i.rev.castAdd s := rfl

/-- An ordinary path is an actual positive path seed plus its tail; this is
valid for either the singleton or the two-vertex seed used by parity. -/
def pathCompoundIso (s t : ℕ) (hs : 0<s) :
    pendantGraph (SimpleGraph.pathGraph s) ⟨0,hs⟩ t ≃g SimpleGraph.pathGraph (t+s) where
  toEquiv := pathCompoundEquiv s t
  map_rel_iff' := by
    intro x y
    cases x with
    | inl x =>
      cases y with
      | inl y => simp only [pathCompoundEquiv_old,SimpleGraph.pathGraph_adj,Fin.val_natAdd,pendantGraph]; omega
      | inr y =>
        have hy := y.isLt
        simp only [pathCompoundEquiv_old,pathCompoundEquiv_tail,SimpleGraph.pathGraph_adj,
          Fin.val_natAdd,Fin.val_castAdd,Fin.val_rev,pendantGraph,Fin.ext_iff]
        omega
    | inr x =>
      cases y with
      | inl y =>
        have hx := x.isLt
        simp only [pathCompoundEquiv_old,pathCompoundEquiv_tail,SimpleGraph.pathGraph_adj,
          Fin.val_natAdd,Fin.val_castAdd,Fin.val_rev,pendantGraph,Fin.ext_iff]
        omega
      | inr y =>
        have hx := x.isLt
        have hy := y.isLt
        simp only [pathCompoundEquiv_tail,SimpleGraph.pathGraph_adj,Fin.val_castAdd,Fin.val_rev,pendantGraph]
        omega

@[simp] theorem pathCompoundIso_tip (s t : ℕ) (hs : 0<s) (ht : 0<t) :
    (pathCompoundIso s t hs (pendantTip t ht)).val=0 := by
  change t-((t-1)+1)=0
  omega

@[simp] theorem pathCompoundIso_exit (s t : ℕ) (hs : 0<s) :
    (pathCompoundIso s t hs (.inl (pathLast hs))).val+1=t+s := by
  change t+(s-1)+1=t+s
  omega

end ExactPath.DecoratedSparse
