import ExactPath.GeneralPacketBudgetPath
import ExactPath.GeneralPacketCorrectedPathCost
import ExactPath.RootedCostBudget
import ExactPath.QuotientAlphaMidpoint

namespace ExactPath.QuotientPacket
open scoped BigOperators
open SparseSizeCorrection

variable {h : ℕ} {Q : SimpleGraph (Fin (h+1))} {root : Fin (h+1)}

/-- Full constructive output retained for either graceful or midpoint-alpha
assembly. Its fields concern actual vertex and edge identities. -/
structure PathPackingWitness (g : GracefulLabeling Q h) (E : RootedEdgeEncoding Q root)
    (k : Fin (h+1) → ℕ) (hk : ∀ i,0<k i) (entry exitPort : ∀ i,i≠root → Bool) where
  bits : Fin (h+1) → Bool
  indexing : ∀ i,AlphaIndexing (SimpleGraph.pathGraph (k i))
    (pathLowWidth k bits i) (pathHighWidth k bits i)
  colors : ∀ i p,(indexing i |>.vertex (pathTip (k i) (hk i) p)).isLeft=
    lowForBit i (tipBand (k i) (bits i) p)
  bridge_lengths : ∀ e : Q.edgeSet,
    Nat.dist (NestedPacket.vertexRank indexing ((rootedPorts E (fun i => Fin (k i))
      (fun i hi => pathTip (k i) (hk i) (entry i hi))
      (fun i hi => pathTip (k (E.parent i)) (hk (E.parent i)) (exitPort i hi))).left e)).val
      (NestedPacket.vertexRank indexing ((rootedPorts E (fun i => Fin (k i))
      (fun i hi => pathTip (k i) (hk i) (entry i hi))
      (fun i hi => pathTip (k (E.parent i)) (hk (E.parent i)) (exitPort i hi))).right e)).val =
      vacancy (a := pathLowWidth k bits) (b := pathHighWidth k bits) g e
  same_bits : ∀ i (hi : i≠root),∃ bit : Bool,
    ((indexing (E.parent i)).vertex (pathTip (k (E.parent i)) (hk (E.parent i)) (exitPort i hi))).isLeft=
      lowForBit (E.parent i) bit ∧
    ((indexing i).vertex (pathTip (k i) (hk i) (entry i hi))).isLeft=lowForBit i bit

namespace PathPackingWitness
variable {g : GracefulLabeling Q h} {E : RootedEdgeEncoding Q root}
  {k : Fin (h+1) → ℕ} {hk : ∀ i,0<k i} {entry exitPort : ∀ i,i≠root → Bool}

 theorem graceful (w : PathPackingWitness g E k hk entry exitPort) :
    Graceful (graph Q (fun i => Fin (k i)) (fun i => SimpleGraph.pathGraph (k i))
      (rootedPorts E (fun i => Fin (k i))
        (fun i hi => pathTip (k i) (hk i) (entry i hi))
        (fun i hi => pathTip (k (E.parent i)) (hk (E.parent i)) (exitPort i hi)))) :=
  ⟨_,⟨indexedGracefulPacking g _ _ w.indexing _ w.bridge_lengths⟩⟩

 theorem alpha (gA : AlphaLabeling Q h) (hmid : 2*gA.cut=h+1)
    (hdepth : ∀ i,depth gA.toGracefulLabeling i=i)
    (w : PathPackingWitness gA.toGracefulLabeling E k hk entry exitPort) :
    Alpha (graph Q (fun i => Fin (k i)) (fun i => SimpleGraph.pathGraph (k i))
      (rootedPorts E (fun i => Fin (k i))
        (fun i hi => pathTip (k i) (hk i) (entry i hi))
        (fun i hi => pathTip (k (E.parent i)) (hk (E.parent i)) (exitPort i hi)))) := by
  refine ⟨_,⟨balancedIndexedAlphaPacking gA _ _ w.indexing hmid hdepth _ w.bridge_lengths ?_⟩⟩
  intro e
  obtain ⟨⟨i,hi⟩,rfl⟩ := E.edge_surjective e
  rw [rootedPorts_left,rootedPorts_right]
  exact w.same_bits i hi

end PathPackingWitness

/-- Corrected-band application. All colors, physical band orientations, allowed
width shifts, root potential, actual endpoint orders and bridge lengths are
constructed. The sole global quantitative input is the explicit edge-cost sum. -/
theorem corrected_path_packing_witness
    (g : GracefulLabeling Q h) (hdepth : ∀ i,depth g i=i)
    (E : RootedEdgeEncoding Q root)
    (l₀ u₀ l u : Fin (h+1) → ℕ) (hlo : ∀ i,l i≤u i) (hhi : ∀ i,u i≤l i+1)
    (hk : ∀ i,0<l i+u i)
    (c : ℕ → ℤ) (h0 : c 0=0) (hend : c (h+1)=0)
    (hl : ∀ i,(l i : ℤ)=l₀ i+widthChange c i.val)
    (hu : ∀ i,(u i : ℤ)=u₀ i+widthChange c i.val)
    (W : ℕ) (hWl : ∀ i,W≤l₀ i ∧ l₀ i≤W+2) (hWu : ∀ i,W≤u₀ i ∧ u₀ i≤W+2)
    (entry exitPort : ∀ i,i≠root → Bool)
    (A B : ℕ) (hmin : ∀ i,A≤l i) (hlarge : 8*B+16≤A)
    (hcost : (∑ v : {i : Fin (h+1) // i≠root},ComparablePacketGeometry.correctedEdgeCost g E c v)≤B) :
    Nonempty (PathPackingWitness g E (fun i => l i+u i) hk entry exitPort) := by
  classical
  let k := fun i => l i+u i
  obtain ⟨bits,_,hbits⟩ := exists_consistent_path_bits E k entry exitPort
  let cost := correctedPathCost g E c
  have htotal : (∑ i,cost i)≤B := by
    rw [show (∑ i,cost i)=(∑ i,correctedPathCost g E c i) from rfl,sum_correctedPathCost]
    exact hcost
  obtain ⟨budget,_,hstep,hbound⟩ := exists_rooted_total_budget E cost 0
  have hbound' : ∀ i,budget i≤B := fun i => le_trans (by simpa using hbound i) htotal
  have hwidth : ∀ i,A≤k i/2 := by
    intro i
    have hh := path_halves_of_bands (l i) (u i) (hlo i) (hhi i)
    dsimp [k]
    rw [hh.1]
    exact hmin i
  have hd := corrected_path_cost_bound g E hdepth l₀ u₀ l u hlo hhi c h0 hend hl hu W hWl hWu
    entry exitPort bits hbits
  obtain ⟨f,hcolors,hports,hsame⟩ := budgeted_path_indexed_witness g E k hk entry exitPort bits hbits
    A B budget cost hbound' hstep hlarge hwidth hd
  exact ⟨⟨bits,f,hcolors,hports,hsame⟩⟩

end ExactPath.QuotientPacket
