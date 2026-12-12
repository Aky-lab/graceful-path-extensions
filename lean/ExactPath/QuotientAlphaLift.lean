import ExactPath.QuotientAlphaMidpoint
import ExactPath.QuotientPacketLift

namespace ExactPath.QuotientPacket
open scoped BigOperators

/-- The constructed robust path orders are alpha when the quotient alpha cut
is its midpoint. Same-bit port choices are constructed, not extra premises. -/
theorem robust_alpha_path_packing_indexed {h : ℕ} {Q : SimpleGraph (Fin (h+1))}
    (g : AlphaLabeling Q h) (hmid : 2*g.cut=h+1)
    (hdepth : ∀ i,depth g.toGracefulLabeling i=i)
    {r : Fin (h+1)} (E : RootedEdgeEncoding Q r)
    (hrank : ∀ i,E.rank i<h+1)
    (k : Fin (h+1) → ℕ) (hk : ∀ i,0<k i)
    (entry exitPort : ∀ i,i≠r → Bool)
    (A D : ℕ) (hlarge : 8*(h+1)*(2*(h+1)+1)*D+16≤A)
    (hklo : ∀ i,A≤k i/2) (hkhi : ∀ i,(k i+1)/2≤A+D) :
    Alpha (graph Q (fun i => Fin (k i)) (fun i => SimpleGraph.pathGraph (k i))
      (rootedPorts E (fun i => Fin (k i))
        (fun i hi => pathTip (k i) (hk i) (entry i hi))
        (fun i hi => pathTip (k (E.parent i)) (hk (E.parent i)) (exitPort i hi)))) := by
  obtain ⟨bits,f,hbits,hcolors,hports⟩ := robust_path_packing_indexed_witness
    g.toGracefulLabeling hdepth E hrank k hk entry exitPort A D hlarge hklo hkhi
  refine ⟨_,⟨balancedIndexedAlphaPacking g _ _ f hmid hdepth _ hports ?_⟩⟩
  intro e
  obtain ⟨⟨i,hi⟩,rfl⟩ := E.edge_surjective e
  rw [rootedPorts_left,rootedPorts_right]
  refine ⟨tipBand (k i) (bits i) (entry i hi),?_,?_⟩
  · rw [hcolors,hbits]
  · exact hcolors _ _

theorem robust_alpha_path_lift_depth {h : ℕ} {Q : SimpleGraph (Fin (h+1))}
    (g : AlphaLabeling Q h) (hmid : 2*g.cut=h+1)
    (hdepth : ∀ i,depth g.toGracefulLabeling i=i) (hQ : Q.IsTree)
    (k : Fin (h+1) → ℕ) (hk : ∀ i,0<k i) (p : Ports Q (fun _ => Bool))
    (A D : ℕ) (hlarge : 8*(h+1)*(2*(h+1)+1)*D+16≤A)
    (hklo : ∀ i,A≤k i/2) (hkhi : ∀ i,(k i+1)/2≤A+D) :
    Alpha (graph Q (fun i => Fin (k i)) (fun i => SimpleGraph.pathGraph (k i))
      (p.map (fun i => pathTip (k i) (hk i)))) := by
  obtain ⟨E₀⟩ := exists_rootedEdgeEncoding Q 0 hQ
  obtain ⟨E,_,hrank⟩ := exists_bounded_encoding E₀
  simp only [Fintype.card_fin] at hrank
  obtain ⟨entry,exitPort,hports⟩ := exists_rooted_ports E p
  have hh := robust_alpha_path_packing_indexed g hmid hdepth E hrank k hk
    entry exitPort A D hlarge hklo hkhi
  have he := ports_graph_eq (fun i => SimpleGraph.pathGraph (k i))
    (map_rooted_ports_endpoints E p (fun i => pathTip (k i) (hk i)) entry exitPort hports)
  rw [he]
  exact hh

/-- No indexing or rooted-encoding provider remains in the general midpoint
alpha lift. The actual target uses exactly the supplied paths and incidences. -/
theorem robust_alpha_path_lift {I : Type*} {Q : SimpleGraph I} {h : ℕ}
    (g : AlphaLabeling Q h) (hmid : 2*g.cut=h+1) (hQ : Q.IsTree)
    (k : I → ℕ) (hk : ∀ i,0<k i) (p : Ports Q (fun _ => Bool))
    (A D : ℕ) (hlarge : 8*(h+1)*(2*(h+1)+1)*D+16≤A)
    (hklo : ∀ i,A≤k i/2) (hkhi : ∀ i,(k i+1)/2≤A+D) :
    Alpha (graph Q (fun i => Fin (k i)) (fun i => SimpleGraph.pathGraph (k i))
      (p.map (fun i => pathTip (k i) (hk i)))) := by
  let d := depth g.toGracefulLabeling
  let H := reindexedQuotient Q d
  let gH := g.pullback (quotientIso Q d)
  have hH : H.IsTree := (quotientIso Q d).isTree_iff.mpr hQ
  have hd : ∀ i,depth gH.toGracefulLabeling i=i := reindexed_depth Q g.toGracefulLabeling
  have hh := robust_alpha_path_lift_depth gH hmid hd hH (fun j => k (d.symm j))
    (fun j => hk (d.symm j)) (reindexedPorts Q d (fun _ => Bool) p) A D hlarge
    (fun j => hklo (d.symm j)) (fun j => hkhi (d.symm j))
  have hi := reindexedGraphIso Q d (fun i => Fin (k i))
    (fun i => SimpleGraph.pathGraph (k i)) (p.map (fun i => pathTip (k i) (hk i)))
  apply (alpha_iso_iff hi).mp
  rw [reindexedPorts_map]
  exact hh

end ExactPath.QuotientPacket
