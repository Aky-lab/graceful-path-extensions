import ExactPath.ComparablePacketSums
import ExactPath.RootedWeightedIncidence

namespace ExactPath.ComparablePacketGeometry
open scoped BigOperators
open QuotientPacket SparseSizeCorrection

variable {I : Type*} {Q : SimpleGraph I} {h : ℕ} (g : GracefulLabeling Q h)

/-- A vertex is charged for both its complementary starts. This dominates
whichever endpoint color is chosen, without choosing or presuming that color. -/
noncomputable def correctionVertexWeight (c : ℕ → ℤ) (v : I) : ℤ :=
  |blockStartChange c (h+1) (evenBlock g v).val|+
  |blockStartChange c (h+1) (oddBlock g v).val|+
  |widthChange c (depth g v).val|

 theorem correctionVertexWeight_nonneg (c : ℕ → ℤ) (v : I) :
    0≤correctionVertexWeight g c v := by unfold correctionVertexWeight; positivity

/-- Degree-bounded actual incidence costs fit the paper's sparse correction
budget. The physical block partition and vacant-length bijection are proved,
not supplied as combinatorial weights. -/
theorem correction_incidence_bound [Fintype I] [Fintype Q.edgeSet]
    {m : ℕ} {name : Fin (h+1) → Fin m} {H : ℕ} {p : Fin (h+1) → ℕ}
    {S : Fin m → ℕ} {d : Fin m → ℤ}
    (r : CorrectedComparableBaseline name H p S d) :
    (2*m:ℤ)*(∑ v : I,correctionVertexWeight g r.c v)+
      (∑ e : Q.edgeSet,|suffixChange r.c (h+1) ((vacancyCut g e).val+1)|)≤
        16*((m:ℤ)+1)^2*(∑ j,|d j|) := by
  classical
  have hb := r.incidence_drift_bound (fun _ => 2*m) (fun _ => 2*m) (fun _ => 1)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
  have hs := sum_physical_blocks g (fun j => |blockStartChange r.c (h+1) j|)
  have hp := sum_depths g (fun j => |widthChange r.c j|)
  have hv := sum_vacancy_changes g (fun j => |suffixChange r.c (h+1) j|)
    (abs_nonneg _)
  have hw : (∑ v : I,correctionVertexWeight g r.c v)=
      (∑ j∈Finset.range (2*(h+1)),|blockStartChange r.c (h+1) j|)+
      (∑ j∈Finset.range (h+1),|widthChange r.c j|) := by
    simp only [correctionVertexWeight,Finset.sum_add_distrib] at *
    omega
  rw [hw]
  simp only [Nat.cast_mul,Nat.cast_ofNat,one_mul] at hb
  simp_rw [← Finset.mul_sum] at hb
  norm_num at hb
  dsimp only at hv
  nlinarith

/-- Natural form of the literal absolute correction charges. -/
noncomputable def correctionVertexWeightNat (c : ℕ → ℤ) (v : I) : ℕ :=
  (blockStartChange c (h+1) (evenBlock g v).val).natAbs+
  (blockStartChange c (h+1) (oddBlock g v).val).natAbs+
  (widthChange c (depth g v).val).natAbs

@[simp] theorem cast_correctionVertexWeightNat (c : ℕ → ℤ) (v : I) :
    (correctionVertexWeightNat g c v:ℤ)=correctionVertexWeight g c v := by
  simp [correctionVertexWeightNat,correctionVertexWeight,Int.natCast_natAbs]

/-- Actual incoming-edge cost, independent of all later color choices. -/
noncomputable def correctedEdgeCost {root : I} (E : RootedEdgeEncoding Q root)
    (c : ℕ → ℤ) (v : {i : I // i≠root}) : ℕ :=
  4*(h+1)+2+correctionVertexWeightNat g c (E.parent v.val)+
    correctionVertexWeightNat g c v.val+
    (suffixChange c (h+1) ((vacancyCut g (E.edge v)).val+1)).natAbs

/-- The sparse budget is discharged from the actual graph degree and the
constructed rooted edge bijection. No route multiplicity premise remains. -/
theorem corrected_edge_cost_sum [Fintype I] [DecidableEq I] [DecidableRel Q.Adj]
    {root : I} (E : RootedEdgeEncoding Q root)
    {m : ℕ} {name : Fin (h+1) → Fin m} {H : ℕ} {p : Fin (h+1) → ℕ}
    {S : Fin m → ℕ} {d : Fin m → ℤ}
    (r : CorrectedComparableBaseline name H p S d)
    (hdegree : ∀ v,Q.degree v≤2*m) :
    (∑ v : {i : I // i≠root},correctedEdgeCost g E r.c v)≤
      6*(h+1)^2+16*(m+1)^2*(∑ j,(d j).natAbs) := by
  classical
  have hc : Fintype.card {i : I // i≠root}=h := by
    exact (Fintype.card_congr E.edgeEquiv).trans g.card_edges
  have he := E.sum_endpoint_le_degree_bound (correctionVertexWeight g r.c) (2*m)
    (correctionVertexWeight_nonneg g r.c) (fun v => by exact_mod_cast hdegree v)
  have hv := E.edgeEquiv.sum_comp
    (fun e => |suffixChange r.c (h+1) ((vacancyCut g e).val+1)|)
  change (∑ v : {i : I // i≠root},|suffixChange r.c (h+1) ((vacancyCut g (E.edge v)).val+1)|)=_ at hv
  have hb := correction_incidence_bound g r
  have hbase : (h:ℤ)*(4*((h:ℤ)+1)+2)≤6*((h:ℤ)+1)^2 := by
    nlinarith [Nat.cast_nonneg (α:=ℤ) h]
  have hs : ((∑ v : {i : I // i≠root},correctedEdgeCost g E r.c v):ℤ)=
      (h:ℤ)*(4*((h:ℤ)+1)+2)+
      (∑ v : {i : I // i≠root},(correctionVertexWeight g r.c (E.parent v.val)+
        correctionVertexWeight g r.c v.val))+
      (∑ e : Q.edgeSet,|suffixChange r.c (h+1) ((vacancyCut g e).val+1)|) := by
    simp only [correctedEdgeCost,Nat.cast_sum,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
      cast_correctionVertexWeightNat,Int.natCast_natAbs,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_univ, hc, nsmul_eq_mul]
    rw [hv]
    ring
  have hfinal : ((∑ v : {i : I // i≠root},correctedEdgeCost g E r.c v):ℤ)≤
      6*((h:ℤ)+1)^2+16*((m:ℤ)+1)^2*(∑ j,|d j|) := by
    rw [hs]
    linarith
  have hcast : (∑ j,|d j|)=((∑ j,(d j).natAbs):ℤ) := by
    simp [Int.natCast_natAbs]
  rw [hcast] at hfinal
  exact_mod_cast hfinal

end ExactPath.ComparablePacketGeometry
