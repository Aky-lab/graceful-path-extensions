import ExactPath.GeneralPacketCorrectedPathCost
import ExactPath.GeneralPacketSparseCompoundArithmetic
import ExactPath.RootedCostBudget

namespace ExactPath.QuotientPacket
open scoped BigOperators
open ComparablePacketGeometry

 theorem sparse_compound_budget {h m : ℕ} {Q : SimpleGraph (Fin (h+1))}
    (g : GracefulLabeling Q h) {root : Fin (h+1)} (E : RootedEdgeEncoding Q root)
    {name : Fin (h+1) → Fin m} {H : ℕ} {p : Fin (h+1) → ℕ}
    {S : Fin m → ℕ} {d : Fin m → ℤ} (r : CorrectedComparableBaseline name H p S d)
    (hdegree : ∀ v,Q.degree v≤2*m) (C : ℕ) :
    ∃ budget : Fin (h+1) → ℕ,C≤budget root ∧
      (∀ i (hi : i≠root),budget (E.parent i)+
        (correctedEdgeCost g E r.c ⟨i,hi⟩+(4*(h+1)+2)*C)+C≤budget i) ∧
      ∀ i,budget i≤6*(h+1)^2*(C+1)+16*(m+1)^2*(∑j,(d j).natAbs)+(h+2)*C := by
  classical
  let cost := fun i => correctedPathCost g E r.c i+(4*(h+1)+2)*C+C
  obtain ⟨budget,hroot,hstep,hbound⟩ := exists_rooted_total_budget E cost C
  refine ⟨budget,by omega,?_,?_⟩
  · intro i hi
    have hh := hstep i hi
    dsimp [cost] at hh
    rw [correctedPathCost_child g E r.c i hi] at hh
    simpa only [correctedBridgeCost,Nat.add_assoc] using hh
  · intro i
    have ht := corrected_edge_cost_sum g E r (fun v => by
      simpa only [← SimpleGraph.card_neighborSet_eq_degree,Fintype.card_eq_nat_card] using hdegree v)
    rw [← sum_correctedPathCost] at ht
    have hb := hbound i
    dsimp [cost] at hb
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul] at hb
    have hh : (h+1)*(4*(h+1)+2)≤6*(h+1)^2 := by nlinarith
    have hh' := Nat.mul_le_mul_right C hh
    nlinarith

end ExactPath.QuotientPacket
