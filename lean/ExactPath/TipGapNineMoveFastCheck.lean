import ExactPath.TipGapNineFastCheck
import ExactPath.TipGapFiniteSuccessCounts

namespace ExactPath.TipGap.Finite
open RegularGap
set_option maxHeartbeats 0

def nineFirstB (t : List (Fin 9)) (h : ℕ) : Bool :=
  match t with
  | [a,b,c,d,e,f,g,j,i] => distinctNat
      [Nat.dist (openRank h a) (openRank h b),
       Nat.dist (openRank h a) (openRank h c),
       Nat.dist (openRank h a) (openRank h d),
       Nat.dist (openRank h a) (openRank h e),
       Nat.dist (openRank h b) (openRank h f),
       Nat.dist (openRank h b) (openRank h g),
       Nat.dist (openRank h f) (openRank h j),
       Nat.dist (openRank h g) (openRank h i),Nat.dist (openRank h i) h]
  | _ => decide (firstInventory nineCode 8 (tableFunction t) h).Nodup

theorem nineFirstB_correct (t : List (Fin 9)) (h : ℕ) :
    nineFirstB t h=decide (firstInventory nineCode 8 (tableFunction t) h).Nodup := by
  unfold nineFirstB
  split
  next a b c d e f g j i => rw [distinctNat_correct]; rfl
  next => rfl

def nineFinalB (t : List (Fin 9)) (φ : ℕ → ℕ) (x y : ℕ) : Bool :=
  match t with
  | [a,b,c,d,e,f,g,h,i] => distinctNat
      [Nat.dist (φ a) (φ b),Nat.dist (φ a) (φ c),Nat.dist (φ a) (φ d),
       Nat.dist (φ a) (φ e),Nat.dist (φ b) (φ f),Nat.dist (φ b) (φ g),
       Nat.dist (φ f) (φ h),Nat.dist (φ g) (φ i),Nat.dist (φ i) x,Nat.dist x y]
  | _ => decide (finalInventory nineCode 8 (tableFunction t) φ x y).Nodup

theorem nineFinalB_correct (t : List (Fin 9)) (φ : ℕ → ℕ) (x y : ℕ) :
    nineFinalB t φ x y=decide (finalInventory nineCode 8 (tableFunction t) φ x y).Nodup := by
  unfold nineFinalB
  split
  next a b c d e f g h i => rw [distinctNat_correct]; rfl
  next => rfl

def nineJointPossible (t : List (Fin 9)) : Bool :=
  (List.range 11).any fun x => (List.range 11).any fun y =>
    decide (x≠y) && nineFinalB t (openTwo x y) x y

def nineAdjacentPossible (t : List (Fin 9)) : Bool :=
  (List.range 11).any fun x => (List.range 11).any fun y =>
    decide (Nat.dist x y=1) && nineFinalB t (openTwo x y) x y

def nineSequentialPossible (t : List (Fin 9)) : Bool :=
  (List.range 10).any fun h => (List.range 11).any fun s =>
    nineFirstB t h && nineFinalB t (fun v => openRank s (openRank h v)) (openRank s h) s

theorem nine_joint_fast_exact : jointTables nineCode 8=
    (countedTables nineCode).filter nineJointPossible := by
  unfold jointTables jointTablesFor nineJointPossible
  simp only [nineFinalB_correct,Bool.decide_and]

theorem nine_adjacent_fast_exact : adjacentTables nineCode 8=
    (countedTables nineCode).filter nineAdjacentPossible := by
  unfold adjacentTables jointTablesFor nineAdjacentPossible
  simp only [nineFinalB_correct,Bool.decide_and]

theorem nine_sequential_fast_exact : sequentialTables nineCode 8=
    (countedTables nineCode).filter nineSequentialPossible := by
  unfold sequentialTables nineSequentialPossible
  simp only [nineFirstB_correct,nineFinalB_correct,Bool.decide_and]

end ExactPath.TipGap.Finite
