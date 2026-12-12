import ExactPath.TipGapFiniteOrderChunks
import ExactPath.TipGapSmallExamples

/-! A proved lightweight Boolean checker for the actual nine-vertex graph.
Its literal edge-length formula avoids repeated finite-function decoding during
kernel certificate reduction. No source enumeration is assumed by this file. -/
namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0

/-- Boolean pairwise distinction without constructing intermediate `Decidable`
proof fields during the finite computation. -/
def distinctNat : List ℕ → Bool
  | [] => true
  | a::l => !(l.contains a) && distinctNat l

theorem distinctNat_correct (l : List ℕ) : distinctNat l=decide l.Nodup := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [distinctNat,List.nodup_cons,ih]

theorem nine_expanded_lengths (a b c d e f g h i : Fin 9) :
    codeLengths nineCode (fun v => (tableFunction [a,b,c,d,e,f,g,h,i] v).val) =
      [Nat.dist a b,Nat.dist a c,Nat.dist a d,Nat.dist a e,
       Nat.dist b f,Nat.dist b g,Nat.dist f h,Nat.dist g i] := rfl

def nineGoodB (t : List (Fin 9)) : Bool :=
  match t with
  | [a,b,c,d,e,f,g,h,i] => distinctNat
      [Nat.dist a b,Nat.dist a c,Nat.dist a d,Nat.dist a e,
       Nat.dist b f,Nat.dist b g,Nat.dist f h,Nat.dist g i]
  | _ => decide (tableGood nineCode t)

theorem nineGoodB_correct (t : List (Fin 9)) : nineGoodB t=decide (tableGood nineCode t) := by
  unfold nineGoodB
  split
  next a b c d e f g h i =>
    rw [distinctNat_correct]
    rfl
  next => rfl

def nineInsertionFast (a b c : Fin 9) (l : List (List (Fin 9))) : List (List (Fin 9)) :=
  ((l.flatMap (List.permutations'Aux c)).map (fun t => a::b::t)).filter nineGoodB

theorem nineInsertionFast_correct (a b c : Fin 9) (l : List (List (Fin 9))) :
    insertionFilter nineCode a b c l=nineInsertionFast a b c l := by
  have hf : nineGoodB=(fun t => decide (tableGood nineCode t)) := funext nineGoodB_correct
  simp only [insertionFilter,nineInsertionFast,hf]

end ExactPath.TipGap.Finite
