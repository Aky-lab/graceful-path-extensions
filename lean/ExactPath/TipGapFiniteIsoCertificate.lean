import ExactPath.TipGapFiniteGraphIso

namespace ExactPath.TipGap.Finite

/-- An explicit permutation of named vertices and named edges. -/
structure IsoCertificate (n : ℕ) where
  vertex : Fin (n+1) → Fin (n+1)
  edge : Fin n → Fin n

def IsoCertificate.Valid {n : ℕ} (p q : ParentCode n) (c : IsoCertificate n) : Prop :=
  Function.Injective c.vertex ∧ Function.Injective c.edge ∧ c.vertex 0=0 ∧
    ∀ i, (codeEdge p i).map c.vertex = codeEdge q (c.edge i)

instance instDecidableIsoCertificateValid {n : ℕ} (p q : ParentCode n) (c : IsoCertificate n) : Decidable (c.Valid p q) := by
  unfold IsoCertificate.Valid
  infer_instance

/-- The finite check yields a genuine root-preserving graph isomorphism.
The edge permutation proves both preservation and reflection of adjacency. -/
noncomputable def IsoCertificate.iso {n : ℕ} {p q : ParentCode n}
    (c : IsoCertificate n) (hc : c.Valid p q) : codeGraph p ≃g codeGraph q where
  toEquiv := Equiv.ofBijective c.vertex
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hc.1,rfl⟩)
  map_rel_iff' := by
    intro x y
    change ((∃ j, codeEdge q j = s(c.vertex x,c.vertex y)) ∧ c.vertex x ≠ c.vertex y) ↔
      ((∃ i, codeEdge p i = s(x,y)) ∧ x ≠ y)
    constructor
    · rintro ⟨⟨j,hj⟩,hne⟩
      have hs := (Fintype.bijective_iff_injective_and_card c.edge).mpr ⟨hc.2.1,rfl⟩
      obtain ⟨i,rfl⟩ := hs.2 j
      refine ⟨⟨i,?_⟩,fun h => hne (congrArg c.vertex h)⟩
      exact Sym2.map.injective hc.1 ((hc.2.2.2 i).trans hj)
    · rintro ⟨⟨i,hi⟩,hne⟩
      refine ⟨⟨c.edge i,?_⟩,fun h => hne (hc.1 h)⟩
      exact (hc.2.2.2 i).symm.trans (congrArg (Sym2.map c.vertex) hi)

@[simp] theorem IsoCertificate.iso_root {n : ℕ} {p q : ParentCode n}
    (c : IsoCertificate n) (hc : c.Valid p q) : c.iso hc 0 = 0 := hc.2.2.1

end ExactPath.TipGap.Finite
