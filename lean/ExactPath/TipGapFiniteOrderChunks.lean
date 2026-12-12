import ExactPath.TipGapFiniteOrderEnumeration

/-! Exact order-preserving partition of the factorial certificate search.
The partition lemmas are generic list identities, not assumptions about a search. -/
namespace ExactPath.TipGap.Finite

set_option maxHeartbeats 0

def insertionFilter {n : ℕ} (p : ParentCode n) (a b c : Fin (n+1))
    (l : List (List (Fin (n+1)))) : List (List (Fin (n+1))) :=
  ((l.flatMap (List.permutations'Aux c)).map (fun t => a::b::t)).filter (tableGood p)

@[simp] theorem insertionFilter_nil {n : ℕ} (p : ParentCode n) (a b c : Fin (n+1)) :
    insertionFilter p a b c []=[] := rfl

theorem insertionFilter_append {n : ℕ} (p : ParentCode n) (a b c : Fin (n+1))
    (l r : List (List (Fin (n+1)))) :
    insertionFilter p a b c (l++r)=insertionFilter p a b c l++insertionFilter p a b c r := by
  simp only [insertionFilter,List.flatMap_append,List.map_append,List.filter_append]

theorem insertionFilter_take_drop {n : ℕ} (p : ParentCode n) (a b c : Fin (n+1))
    (l : List (List (Fin (n+1)))) (k : ℕ) :
    insertionFilter p a b c l =
      insertionFilter p a b c (l.take k)++insertionFilter p a b c (l.drop k) := by
  rw [← insertionFilter_append,List.take_append_drop]

theorem six_permutations_length {α : Type*} (l : List α) (h : l.length=6) :
    l.permutations'.length=720 := by
  calc
    _ = l.permutations.length := (List.permutations_perm_permutations' l).length_eq.symm
    _ = l.length.factorial := List.length_permutations l
    _ = 720 := by rw [h]; decide

theorem pairTables_insertionFilter {n : ℕ} (p : ParentCode n) (a b c : Fin (n+1))
    (r : List (Fin (n+1))) (hab : a≠b)
    (hr : ((List.finRange (n+1)).erase a).erase b=c::r) :
    pairTables p a b=insertionFilter p a b c r.permutations' := by
  simp only [pairTables,if_neg hab,hr,List.permutations',insertionFilter]

theorem insertionFilter_eight_chunks {n : ℕ} (p : ParentCode n) (a b c : Fin (n+1))
    (l : List (List (Fin (n+1)))) (hl : l.length≤720) :
    insertionFilter p a b c l =
      insertionFilter p a b c ((l.drop 0).take 90) ++
      insertionFilter p a b c ((l.drop 90).take 90) ++
      insertionFilter p a b c ((l.drop 180).take 90) ++
      insertionFilter p a b c ((l.drop 270).take 90) ++
      insertionFilter p a b c ((l.drop 360).take 90) ++
      insertionFilter p a b c ((l.drop 450).take 90) ++
      insertionFilter p a b c ((l.drop 540).take 90) ++
      insertionFilter p a b c ((l.drop 630).take 90) := by
  rw [insertionFilter_take_drop p a b c l 90]
  rw [insertionFilter_take_drop p a b c (l.drop 90) 90]
  simp only [List.drop_drop]
  rw [insertionFilter_take_drop p a b c (l.drop 180) 90]
  simp only [List.drop_drop]
  rw [insertionFilter_take_drop p a b c (l.drop 270) 90]
  simp only [List.drop_drop]
  rw [insertionFilter_take_drop p a b c (l.drop 360) 90]
  simp only [List.drop_drop]
  rw [insertionFilter_take_drop p a b c (l.drop 450) 90]
  simp only [List.drop_drop]
  rw [insertionFilter_take_drop p a b c (l.drop 540) 90]
  simp only [List.drop_drop]
  rw [insertionFilter_take_drop p a b c (l.drop 630) 90]
  simp only [List.drop_drop]
  rw [List.drop_eq_nil_of_le hl,insertionFilter_nil]
  simp only [List.drop_zero,List.append_nil,List.append_assoc]

end ExactPath.TipGap.Finite
