import ExactPath.TipGapRootedFamily

namespace ExactPath.TipGap.Finite
universe u

/-- Every actual rooted tree with at most nine vertices admits at least one of
the two insertion rules. Both ordinary labelings and graph isomorphisms are
constructed from kernel-checked certificates. -/
theorem all_rooted_trees_through_nine {V : Type u} [Fintype V]
    (G : SimpleGraph V) (r : V) (hG : G.IsTree) (hsize : Nat.card V≤9) :
    HasSequential G r ∨ HasAdjacent G r := by
  obtain ⟨n,hn,i,e,he⟩ := checkedRootedCatalogue.complete G r hG hsize
  rcases rooted_codes_union n hn i with hs | ha
  · left
    have hh := HasSequential.transport e 0 hs
    rwa [he] at hh
  · right
    have hh := HasAdjacent.transport e 0 ha
    rwa [he] at hh

/-- This is the separate sequential-only lower bound: all actual rooted trees
on fewer than six vertices work without using the adjacent joint rule. -/
theorem all_rooted_trees_below_six {V : Type u} [Fintype V]
    (G : SimpleGraph V) (r : V) (hG : G.IsTree) (hsize : Nat.card V≤5) :
    HasSequential G r := by
  obtain ⟨n,hn,i,e,he⟩ := checkedRootedCatalogue.complete G r hG (by omega)
  have hcard : Nat.card V=n+1 := by rw [← Nat.card_congr e.toEquiv]; simp
  have hs := rooted_codes_sequential n (by omega) i
  have hh := HasSequential.transport e 0 hs
  rwa [he] at hh

/-- Coverage is unique up to a root-preserving graph isomorphism. Together with
`rooted_representative_count`, this certifies the exact 486 rooted types. -/
theorem rooted_type_unique {V : Type u} [Fintype V]
    (G : SimpleGraph V) (r : V) (hG : G.IsTree) (n : ℕ) (hn : n≤8)
    (hcard : Nat.card V=n+1) :
    ∃! i : Fin (rootedCount n),
      Nonempty {e : codeGraph (rootedCode n i) ≃g G // e 0=r} := by
  obtain ⟨m,hm,i,e,he⟩ := checkedRootedCatalogue.complete G r hG (by omega)
  have hsize : Nat.card V=m+1 := by rw [← Nat.card_congr e.toEquiv]; simp
  have hmn : m=n := by omega
  subst m
  refine ⟨i,⟨⟨e,he⟩⟩,?_⟩
  rintro j ⟨⟨e',he'⟩⟩
  apply (rooted_codes_distinct n hn i j (e.trans e'.symm) ?_).symm
  change e'.symm (e 0)=0
  rw [he]
  apply e'.injective
  rw [e'.apply_symm_apply]
  exact he'.symm


/-- A single finite index type for all rooted types through nine vertices. -/
abbrev RootedTypeIndex := Σ n : Fin 9, Fin (rootedCount n)

theorem rooted_type_index_card : Fintype.card RootedTypeIndex=486 := by decide +kernel

/-- The finite index of size486 represents every actual rooted tree through
nine vertices exactly once, with equivalence interpreted as actual graph
isomorphism preserving the chosen root. -/
theorem rooted_type_index_unique {V : Type u} [Fintype V]
    (G : SimpleGraph V) (r : V) (hG : G.IsTree) (hsize : Nat.card V≤9) :
    ∃! a : RootedTypeIndex,
      Nonempty {e : codeGraph (rootedCode a.1 a.2) ≃g G // e 0=r} := by
  obtain ⟨n,hn,i,e,he⟩ := checkedRootedCatalogue.complete G r hG hsize
  let a : RootedTypeIndex := ⟨⟨n,by omega⟩,i⟩
  refine ⟨a,⟨⟨e,he⟩⟩,?_⟩
  rintro ⟨⟨m,hm⟩,j⟩ ⟨⟨e',he'⟩⟩
  have hncard : Nat.card V=n+1 := by rw [← Nat.card_congr e.toEquiv]; simp
  have hmcard : Nat.card V=m+1 := by rw [← Nat.card_congr e'.toEquiv]; simp
  have hmn : m=n := by omega
  subst m
  have hji : j=i := by
    apply rooted_codes_distinct n hn j i (e'.trans e.symm)
    change e.symm (e' 0)=0
    rw [he']
    apply e.injective
    rw [e.apply_symm_apply]
    exact he.symm
  subst j
  rfl

end ExactPath.TipGap.Finite
