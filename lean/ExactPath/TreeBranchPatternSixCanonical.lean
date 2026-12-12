import ExactPath.TreeBranchPatternSortedSpider
import ExactPath.SixArmTransportLongTheorem

/-! # Six actual packet counts with a shortest central packet -/
noncomputable section
namespace ExactPath.TreeBranchPattern

/-- The distinguished packet is kept fixed while the remaining five are
sorted. Thus the actual odd arm is still the selected central source edge. -/
theorem six_even_packets_graceful (n : Fin 6 → ℕ) (hn : ∀ i,6≤n i)
    (heven : ∀ i,n i%2=0) (hsmall : ∀ i,n 0≤n i) :
    ∃ t,Nonempty (GracefulLabeling
      (SpiderCanonical.graph n (fun i=>by have := hn i; omega)) t) := by
  let u := fun i=>n i/2
  have hu : ∀ i,3≤u i := fun i=>by have := hn i; dsimp [u]; omega
  have he : ∀ i,n i=2*u i := fun i=>by have := heven i; dsimp [u]; omega
  have hp : ∀ i,0<2*u i := fun i=>by have := hu i; omega
  have hus : ∀ i,u 0≤u i := fun i=>by have := hsmall i; have := he 0; have := he i; omega
  let p := Tuple.sort (fun i : Fin 5=>u i.succ)
  let v := u ∘ packetIndexPerm p
  have hpos : ∀ i,0<v i := fun i=>by have := hu (packetIndexPerm p i); dsimp [v]; omega
  have hv0 : v 0=u 0 := rfl
  have hmono : Monotone v := by
    intro i j hij
    induction i using Fin.cases with
    | zero =>
      change u 0≤u (packetIndexPerm p j)
      exact hus _
    | succ i =>
      induction j using Fin.cases with
      | zero => have hh := hij; simp at hh
      | succ j =>
        have hij' : i≤j := Fin.succ_le_succ_iff.mp hij
        exact Tuple.monotone_sort (fun i : Fin 5=>u i.succ) hij'
  obtain ⟨_,⟨F⟩⟩ := SixArmTransport.graceful_labeling v hmono hpos (by rw [hv0]; have := hu 0; omega)
  let A := SpiderCanonical.castIso n (fun i=>2*u i)
    (fun i=>by have := hn i; omega) hp he
  let C := canonicalPeripheralReindexIso (fun i=>2*u i) hp p
  exact ⟨_,⟨F.pullback (A.trans C.symm)⟩⟩

end ExactPath.TreeBranchPattern
