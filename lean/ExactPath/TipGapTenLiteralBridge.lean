import ExactPath.TipGapLiteralConverse
import ExactPath.TipGapTheorem

namespace ExactPath.TipGap.Finite
open RegularGap

def tenCode : ParentCode 9 := ![0,1,1,2,3,0,0,0,0]
theorem tenCode_good : GoodParent tenCode := by decide

theorem ten_code_graph : codeGraph tenCode=tenGraph := by
  ext x y
  fin_cases x <;> fin_cases y <;> decide

theorem ten_code_first_graph : codeGraph (appendParent tenCode 5)=oneGraph := by
  ext x y
  fin_cases x <;> fin_cases y <;> decide

theorem ten_code_final_graph : codeGraph (finalCode tenCode 5)=twoGraph := by
  ext x y
  fin_cases x <;> fin_cases y <;> decide

theorem ten_first_compare (f : Fin 10 → Fin 10) (h : ℕ) (v : Fin 11) :
    firstNat f h v=oneRank f h v := by fin_cases v <;> rfl

theorem ten_sequential_compare (f : Fin 10 → Fin 10) (h t : ℕ) (v : Fin 12) :
    extend (fun w => openRank t (firstNat f h w)) t v =
      finalRank f (fun x => openRank t (openRank h x)) (openRank t h) t v := by
  fin_cases v <;> rfl

theorem ten_joint_compare (f : Fin 10 → Fin 10) (x y : ℕ) (v : Fin 12) :
    jointNat f x y v=finalRank f (openTwo x y) x y v := by fin_cases v <;> rfl

/-- The previously proved obstruction rules out the literal graph-extension
predicate used for the rooted minimality theorem, with arbitrary initial order. -/
theorem ten_no_literal_sequential : ¬HasSequential tenGraph 5 := by
  intro hh
  rw [← ten_code_graph] at hh
  have hs := literal_sequential_encoded tenCode_good 5 hh
  unfold EncodedSequential at hs
  rw [ten_code_graph,ten_code_first_graph,ten_code_final_graph] at hs
  obtain ⟨f,h,t,F,H,hF,hH⟩ := hs
  exact ten_no_sequential f h t F H
    (fun v => (hF v).trans (ten_first_compare _ _ _))
    (fun v => (hH v).trans (ten_sequential_compare _ _ _ _))

theorem ten_no_literal_adjacent : ¬HasAdjacent tenGraph 5 := by
  intro hh
  rw [← ten_code_graph] at hh
  have hs := literal_adjacent_encoded tenCode_good 5 hh
  unfold EncodedAdjacent at hs
  rw [ten_code_graph,ten_code_final_graph] at hs
  obtain ⟨f,x,y,hxy,H,hH⟩ := hs
  exact ten_no_adjacent f x y hxy H (fun v => (hH v).trans (ten_joint_compare _ _ _ _))

end ExactPath.TipGap.Finite
