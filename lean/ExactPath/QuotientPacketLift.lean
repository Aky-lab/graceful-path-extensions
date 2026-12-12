import ExactPath.QuotientPacketRobust
import ExactPath.QuotientPacketPortMap

namespace ExactPath.QuotientPacket

/-- Full indexed lifting with no supplied parent map, topological ranks, palette
assignment, band orientation, or global labeling. -/
theorem robust_path_lift_depth {h : ℕ} {Q : SimpleGraph (Fin (h+1))}
    (g : GracefulLabeling Q h) (hdepth : ∀ i,depth g i=i) (hQ : Q.IsTree)
    (k : Fin (h+1) → ℕ) (hk : ∀ i,0<k i) (p : Ports Q (fun _ => Bool))
    (A D : ℕ) (hlarge : 8*(h+1)*(2*(h+1)+1)*D+16≤A)
    (hklo : ∀ i,A≤k i/2) (hkhi : ∀ i,(k i+1)/2≤A+D) :
    Graceful (graph Q (fun i => Fin (k i)) (fun i => SimpleGraph.pathGraph (k i))
      (p.map (fun i => pathTip (k i) (hk i)))) := by
  obtain ⟨E₀⟩ := exists_rootedEdgeEncoding Q 0 hQ
  obtain ⟨E,_,hrank⟩ := exists_bounded_encoding E₀
  simp only [Fintype.card_fin] at hrank
  obtain ⟨entry,exitPort,hports⟩ := exists_rooted_ports E p
  have hh := robust_path_packing_indexed g hdepth E hrank k hk entry exitPort A D hlarge hklo hkhi
  have he := ports_graph_eq (fun i => SimpleGraph.pathGraph (k i))
    (map_rooted_ports_endpoints E p (fun i => pathTip (k i) (hk i)) entry exitPort hports)
  rw [he]
  exact hh

/-- General robust lift for an arbitrary actually gracefully labeled quotient
 tree. Each edge incidence independently chooses either path endpoint, including
repeated use. The target has exactly the given path vertices and quotient edges. -/
theorem robust_path_lift {I : Type*} {Q : SimpleGraph I} {h : ℕ}
    (g : GracefulLabeling Q h) (hQ : Q.IsTree)
    (k : I → ℕ) (hk : ∀ i,0<k i) (p : Ports Q (fun _ => Bool))
    (A D : ℕ) (hlarge : 8*(h+1)*(2*(h+1)+1)*D+16≤A)
    (hklo : ∀ i,A≤k i/2) (hkhi : ∀ i,(k i+1)/2≤A+D) :
    Graceful (graph Q (fun i => Fin (k i)) (fun i => SimpleGraph.pathGraph (k i))
      (p.map (fun i => pathTip (k i) (hk i)))) := by
  let d := depth g
  let H := reindexedQuotient Q d
  let gH := g.pullback (quotientIso Q d)
  have hH : H.IsTree := (quotientIso Q d).isTree_iff.mpr hQ
  have hd : ∀ i,depth gH i=i := reindexed_depth Q g
  have hh := robust_path_lift_depth gH hd hH (fun j => k (d.symm j))
    (fun j => hk (d.symm j)) (reindexedPorts Q d (fun _ => Bool) p) A D hlarge
    (fun j => hklo (d.symm j)) (fun j => hkhi (d.symm j))
  have hi := reindexedGraphIso Q d (fun i => Fin (k i))
    (fun i => SimpleGraph.pathGraph (k i)) (p.map (fun i => pathTip (k i) (hk i)))
  apply (graceful_iso_iff hi).mp
  rw [reindexedPorts_map]
  exact hh

/-- The replacement is an actual tree independently of all labeling choices. -/
theorem path_packet_isTree {I : Type*} {Q : SimpleGraph I} [Fintype I]
    (hQ : Q.IsTree) (k : I → ℕ) (hk : ∀ i,0<k i)
    (p : Ports Q (fun _ => Bool)) :
    (graph Q (fun i => Fin (k i)) (fun i => SimpleGraph.pathGraph (k i))
      (p.map (fun i => pathTip (k i) (hk i)))).IsTree :=
  isTree _ _ _ _ hQ (fun i => pathGraph_isTree (k i) (hk i))

end ExactPath.QuotientPacket
