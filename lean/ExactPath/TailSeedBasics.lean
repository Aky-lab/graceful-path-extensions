import ExactPath.TailExtension

namespace ExactPath
universe u v
variable {V : Type u} {W : Type v}

/-- A finite nonempty tail giving an actual alpha labeling. -/
def HasAlphaTail (G : SimpleGraph V) (r : V) : Prop :=
  ∃ l, 0<l ∧ Alpha (pendantGraph G r l)

/-- Root-preserving isomorphisms extend without altering tail positions. -/
def pendantIso {G : SimpleGraph V} {H : SimpleGraph W} (i : G ≃g H)
    (r : V) (l : ℕ) : pendantGraph G r l ≃g pendantGraph H (i r) l where
  toEquiv := Equiv.sumCongr i.toEquiv (Equiv.refl (Fin l))
  map_rel_iff' := by
    intro a b
    cases a <;> cases b <;> simp [pendantGraph, i.map_rel_iff, i.injective.eq_iff]

/-- Existence of a seed is unchanged by actual rooted graph isomorphism. -/
theorem HasAlphaTail.of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (h : HasAlphaTail G (r : V)) (i : G ≃g H) : HasAlphaTail H (i r) := by
  obtain ⟨l,hl,n,⟨f⟩⟩ := h
  exact ⟨l,hl,n,⟨f.pullback (pendantIso i r l).symm⟩⟩

/-- A pendant path at a singleton is the literal path on one more vertex. -/
def singletonPendantIso [Subsingleton V] (G : SimpleGraph V) (r : V) (l : ℕ) :
    pendantGraph G r l ≃g SimpleGraph.pathGraph (l+1) where
  toEquiv :=
    { toFun := fun v => match v with
        | .inl _ => ⟨0, by omega⟩
        | .inr j => ⟨j.val+1, by omega⟩
      invFun := fun j => if h : j.val=0 then .inl r else .inr ⟨j.val-1,by omega⟩
      left_inv := by
        intro v
        cases v with
        | inl a => simp; exact Subsingleton.elim _ _
        | inr j => simp
      right_inv := by
        intro j
        dsimp only
        split_ifs with hj
        · apply Fin.ext; exact hj.symm
        · apply Fin.ext; dsimp; omega }
  map_rel_iff' := by
    intro a b
    cases a with
    | inl a => cases b with
      | inl b =>
        have hab : a=b := Subsingleton.elim _ _
        subst b
        simp [pendantGraph]
      | inr b =>
        have har : a=r := Subsingleton.elim _ _
        simp [pendantGraph,SimpleGraph.pathGraph_adj,har]
    | inr a => cases b with
      | inl b =>
        have hbr : b=r := Subsingleton.elim _ _
        simp [pendantGraph,SimpleGraph.pathGraph_adj,hbr]
      | inr b => simp [pendantGraph,SimpleGraph.pathGraph_adj]

/-- The induction base needs only one added vertex. -/
theorem hasAlphaTail_singleton [Subsingleton V] (G : SimpleGraph V) (r : V) :
    HasAlphaTail G r := by
  obtain ⟨f,_,_,_⟩ := exists_even_alpha_labeling_path 1 0 (by omega)
  exact ⟨1,by omega,1,⟨f.pullback (singletonPendantIso G r 1)⟩⟩

/-- The seed notion yields an all-parity eventual result. -/
theorem HasAlphaTail.eventually {G : SimpleGraph V} {r : V}
    (h : HasAlphaTail G r) : ∃ L, ∀ l, L≤l → Alpha (pendantGraph G r l) := by
  obtain ⟨l,hl,n,⟨f⟩⟩ := h
  exact alpha_pendant_eventually_of_seed G r l hl f

end ExactPath
