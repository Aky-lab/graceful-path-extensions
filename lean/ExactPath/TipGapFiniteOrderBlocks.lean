import ExactPath.TipGapFiniteOrderChunks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0

theorem insertionFilter_blocks_remainder {n : ℕ} (p : ParentCode n)
    (a b c : Fin (n+1)) (l : List (List (Fin (n+1)))) (B k : ℕ) :
    insertionFilter p a b c l =
      (List.range k).flatMap (fun j => insertionFilter p a b c ((l.drop (B*j)).take B)) ++
        insertionFilter p a b c (l.drop (B*k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = (List.range k).flatMap (fun j => insertionFilter p a b c ((l.drop (B*j)).take B)) ++
          insertionFilter p a b c (l.drop (B*k)) := ih
      _ = _ := by
        rw [insertionFilter_take_drop p a b c (l.drop (B*k)) B]
        simp only [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
          List.append_nil,List.append_assoc,List.drop_drop,Nat.mul_add,Nat.mul_one,Nat.add_comm]

theorem insertionFilter_blocks {n : ℕ} (p : ParentCode n)
    (a b c : Fin (n+1)) (l : List (List (Fin (n+1)))) (B k : ℕ) (hl : l.length≤B*k) :
    insertionFilter p a b c l =
      (List.range k).flatMap (fun j => insertionFilter p a b c ((l.drop (B*j)).take B)) := by
  rw [insertionFilter_blocks_remainder p a b c l B k,List.drop_eq_nil_of_le hl,
    insertionFilter_nil,List.append_nil]

end ExactPath.TipGap.Finite
