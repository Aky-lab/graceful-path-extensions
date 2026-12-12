import ExactPath.QuotientPacketRobustWitness

namespace ExactPath.QuotientPacket

theorem robust_path_packing_indexed {h : ℕ} {Q : SimpleGraph (Fin (h+1))}
    (g : GracefulLabeling Q h) (hdepth : ∀ i, depth g i=i)
    {r : Fin (h+1)} (E : RootedEdgeEncoding Q r)
    (hrank : ∀ i, E.rank i<h+1)
    (k : Fin (h+1) → ℕ) (hk : ∀ i, 0<k i)
    (entry exitPort : ∀ i, i≠r → Bool)
    (A D : ℕ) (hlarge : 8*(h+1)*(2*(h+1)+1)*D+16≤A)
    (hklo : ∀ i, A≤k i/2) (hkhi : ∀ i, (k i+1)/2≤A+D) :
    Graceful (graph Q (fun i => Fin (k i)) (fun i => SimpleGraph.pathGraph (k i))
      (rootedPorts E (fun i => Fin (k i))
        (fun i hi => pathTip (k i) (hk i) (entry i hi))
        (fun i hi => pathTip (k (E.parent i)) (hk (E.parent i)) (exitPort i hi)))) := by
  obtain ⟨bits,f,_,_,hports⟩ := robust_path_packing_indexed_witness g hdepth E hrank
    k hk entry exitPort A D hlarge hklo hkhi
  exact ⟨_,⟨indexedGracefulPacking g _ _ f _ hports⟩⟩

end ExactPath.QuotientPacket
