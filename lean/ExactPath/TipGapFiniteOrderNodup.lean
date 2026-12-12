import ExactPath.TipGapFiniteOrderEnumeration

namespace ExactPath.TipGap.Finite

/-- Membership retains the two rank coordinates used to partition the search. -/
theorem pairTables_prefix {n : ℕ} {p : ParentCode n} {a b : Fin (n+1)}
    {t : List (Fin (n+1))} (ht : t∈pairTables p a b) :
    ∃ l, t=a::b::l := by
  unfold pairTables at ht
  split_ifs at ht
  · simp at ht
  · obtain ⟨l,_,h⟩ := List.mem_map.mp (List.mem_filter.mp ht).1
    exact ⟨l,h.symm⟩

/-- The permutation generator has no repeated outputs; filtering cannot add
repetitions. This is structural and does not enumerate the rank lists. -/
theorem pairTables_nodup {n : ℕ} (p : ParentCode n) (a b : Fin (n+1)) :
    (pairTables p a b).Nodup := by
  unfold pairTables
  split_ifs
  · exact List.nodup_nil
  · apply List.Nodup.filter
    apply List.Nodup.map (fun _ _ h => (List.cons.inj (List.cons.inj h).2).2)
    apply (List.permutations_perm_permutations' _).nodup_iff.mp
    exact List.nodup_permutations _ (((List.nodup_finRange (n+1)).erase a).erase b)

/-- Exact complete named-order enumeration is duplicate-free for every parent
code. Distinct first/second ranks make the permutation groups disjoint. -/
theorem countedTables_nodup {n : ℕ} (p : ParentCode n) :
    (countedTables p).Nodup := by
  unfold countedTables
  apply List.nodup_flatMap.mpr
  constructor
  · intro a _
    apply List.nodup_flatMap.mpr
    refine ⟨fun b _ => pairTables_nodup p a b,?_⟩
    apply (List.nodup_finRange (n+1)).pairwise_of_forall_ne
    intro b _ c _ hbc
    change List.Disjoint (pairTables p a b) (pairTables p a c)
    rw [List.disjoint_left]
    intro t ht ht'
    obtain ⟨l,hl⟩ := pairTables_prefix ht
    obtain ⟨m,hm⟩ := pairTables_prefix ht'
    exact hbc (List.cons.inj (List.cons.inj (hl.symm.trans hm)).2).1
  · apply (List.nodup_finRange (n+1)).pairwise_of_forall_ne
    intro a _ b _ hab
    change List.Disjoint ((List.finRange (n+1)).flatMap (pairTables p a))
      ((List.finRange (n+1)).flatMap (pairTables p b))
    rw [List.disjoint_left]
    intro t ht ht'
    obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp ht
    obtain ⟨d,_,hd⟩ := List.mem_flatMap.mp ht'
    obtain ⟨l,hl⟩ := pairTables_prefix hc
    obtain ⟨m,hm⟩ := pairTables_prefix hd
    exact hab (List.cons.inj (hl.symm.trans hm)).1

end ExactPath.TipGap.Finite
