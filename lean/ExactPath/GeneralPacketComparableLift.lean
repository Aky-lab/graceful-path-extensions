import ExactPath.GeneralPacketCorrectedPath
import ExactPath.ComparablePacketBudget
import ExactPath.QuotientPacketLift

namespace ExactPath.QuotientPacket
open scoped BigOperators
open ComparablePacketGeometry

 theorem corrected_comparable_path_witness {h m : ℕ} {Q : SimpleGraph (Fin (h+1))}
    (g : GracefulLabeling Q h) (hd : ∀ i,depth g i=i) {root : Fin (h+1)}
    (E : RootedEdgeEncoding Q root) {name : Fin (h+1) → Fin m}
    {H : ℕ} {p : Fin (h+1) → ℕ} {S : Fin m → ℕ} {d : Fin m → ℤ}
    (r : CorrectedComparableBaseline name H p S d) (hp : ∀ i,p i≤1)
    (hdegree : ∀ v,Q.degree v≤2*m)
    (hreserve : 100*(((h+1:ℕ):ℝ)+1)^2+200*((m:ℝ)+1)^2*(∑ j,|(d j:ℝ)|)≤(H/(h+1):ℕ))
    (entry exitPort : ∀ i,i≠root → Bool) :
    Nonempty (PathPackingWitness g E (fun i => r.lower i+r.upper i)
      (fun i => lt_of_lt_of_le (by omega : 0<2) (r.size_ge_two i)) entry exitPort) := by
  classical
  apply corrected_path_packing_witness g hd E (PieceBaseline.lower H) (PieceBaseline.upper H p)
    r.lower r.upper (fun i => by have := r.band_difference i; omega)
    (fun i => by have := r.band_difference i; have := hp i; omega) _
    r.c r.boundary_zero r.boundary_end r.lower_eq r.upper_eq (H/(h+1))
    (fun i => ⟨(PieceBaseline.band_bounds H p hp i).1,(PieceBaseline.band_bounds H p hp i).2.1⟩)
    (fun i => (PieceBaseline.band_bounds H p hp i).2.2) entry exitPort
    (H/(h+1)-2*(∑j,(d j).natAbs)) (6*(h+1)^2+16*(m+1)^2*(∑j,(d j).natAbs))
    (fun i => (corrected_band_lower_bound r i).1) (corrected_budget_reserve r hreserve)
  exact corrected_edge_cost_sum g E r (fun v => by simpa only [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_eq_nat_card] using hdegree v)

 theorem corrected_comparable_path_lift_depth {h m : ℕ} {Q : SimpleGraph (Fin (h+1))}
    (g : GracefulLabeling Q h) (hd : ∀ i,depth g i=i) (hQ : Q.IsTree)
    {name : Fin (h+1) → Fin m} {H : ℕ} {p : Fin (h+1) → ℕ}
    {S : Fin m → ℕ} {d : Fin m → ℤ}
    (r : CorrectedComparableBaseline name H p S d) (hp : ∀ i,p i≤1)
    (hdegree : ∀ v,Q.degree v≤2*m)
    (hreserve : 100*(((h+1:ℕ):ℝ)+1)^2+200*((m:ℝ)+1)^2*(∑ j,|(d j:ℝ)|)≤(H/(h+1):ℕ))
    (ports : Ports Q (fun _ => Bool)) :
    Graceful (graph Q (fun i => Fin (r.lower i+r.upper i))
      (fun i => SimpleGraph.pathGraph (r.lower i+r.upper i))
      (ports.map (fun i => pathTip (r.lower i+r.upper i)
        (lt_of_lt_of_le (by omega : 0<2) (r.size_ge_two i))))) := by
  obtain ⟨E⟩ := exists_rootedEdgeEncoding Q 0 hQ
  obtain ⟨entry,exitPort,hports⟩ := exists_rooted_ports E ports
  obtain ⟨w⟩ := corrected_comparable_path_witness g hd E r hp hdegree hreserve entry exitPort
  have he := ports_graph_eq (fun i => SimpleGraph.pathGraph (r.lower i+r.upper i))
    (map_rooted_ports_endpoints E ports (fun i => pathTip (r.lower i+r.upper i)
      (lt_of_lt_of_le (by omega : 0<2) (r.size_ge_two i))) entry exitPort hports)
  rw [he]
  exact w.graceful

 theorem path_packet_graceful_congr {I : Type*} {Q : SimpleGraph I}
    (ports : Ports Q (fun _ => Bool)) (k l : I → ℕ)
    (hk : ∀ i,0<k i) (hl : ∀ i,0<l i) (heq : k=l) :
    Graceful (graph Q (fun i => Fin (k i)) (fun i => SimpleGraph.pathGraph (k i))
      (ports.map (fun i => pathTip (k i) (hk i)))) ↔
    Graceful (graph Q (fun i => Fin (l i)) (fun i => SimpleGraph.pathGraph (l i))
      (ports.map (fun i => pathTip (l i) (hl i)))) := by
  subst l
  rfl

 theorem corrected_comparable_path_lift {I : Type*} [Fintype I] {h m : ℕ}
    {Q : SimpleGraph I} [DecidableRel Q.Adj] (g : GracefulLabeling Q h) (hQ : Q.IsTree)
    {name : Fin (h+1) → Fin m} {H : ℕ} {p : Fin (h+1) → ℕ}
    {S : Fin m → ℕ} {d : Fin m → ℤ}
    (r : CorrectedComparableBaseline name H p S d) (hp : ∀ i,p i≤1)
    (hdegree : ∀ v,Q.degree v≤2*m)
    (hreserve : 100*(((h+1:ℕ):ℝ)+1)^2+200*((m:ℝ)+1)^2*(∑ j,|(d j:ℝ)|)≤(H/(h+1):ℕ))
    (ports : Ports Q (fun _ => Bool)) :
    Graceful (graph Q (fun i => Fin (r.lower (depth g i)+r.upper (depth g i)))
      (fun i => SimpleGraph.pathGraph (r.lower (depth g i)+r.upper (depth g i)))
      (ports.map (fun i => pathTip (r.lower (depth g i)+r.upper (depth g i))
        (lt_of_lt_of_le (by omega : 0<2) (r.size_ge_two (depth g i)))))) := by
  classical
  let e := depth g
  let Q' := reindexedQuotient Q e
  let g' := g.pullback (quotientIso Q e)
  have hQ' : Q'.IsTree := (quotientIso Q e).isTree_iff.mpr hQ
  have hd : ∀ i,depth g' i=i := reindexed_depth Q g
  have hdeg : ∀ i,Q'.degree i≤2*m := by
    intro i
    rw [← (quotientIso Q e).degree_eq i]
    exact hdegree _
  have hh := corrected_comparable_path_lift_depth g' hd hQ' r hp (fun i => by simpa only [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_eq_nat_card] using hdeg i) hreserve
    (reindexedPorts Q e (fun _ => Bool) ports)
  let k := fun i => r.lower (e i)+r.upper (e i)
  have hk : ∀ i,0<k i := fun i => lt_of_lt_of_le (by omega : 0<2) (r.size_ge_two (e i))
  have hi := reindexedGraphIso Q e (fun i => Fin (k i))
    (fun i => SimpleGraph.pathGraph (k i)) (ports.map (fun i => pathTip (k i) (hk i)))
  apply (graceful_iso_iff hi).mp
  rw [reindexedPorts_map]
  apply (path_packet_graceful_congr _ (fun j => k (e.symm j))
    (fun j => r.lower j+r.upper j) _ _ (by funext j; simp [k])).mpr
  exact hh

end ExactPath.QuotientPacket
