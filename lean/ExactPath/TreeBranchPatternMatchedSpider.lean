import ExactPath.TreeBranchPatternMatching
import ExactPath.SpiderAlphaSmallThree
import ExactPath.SpiderAlphaSmallFour

/-! # Normalize a matched spider to the constructed canonical parity family -/
namespace ExactPath.TreeBranchPattern

/-- The odd arm is chosen from the actual matching, moved to position zero,
and absorbed into its hub packet. Every resulting packet order is even. -/
theorem matched_spider_even_packets {k : ℕ} (n : Fin (k+1) → ℕ)
    (hmin : ∀ i,3 ≤ n i) (P : ValleyPerfectPairing (starPathGraph n)) :
    ∃ (u : Fin (k+1) → ℕ) (hu : ∀ i,2 ≤ u i),
      Nonempty (SpiderCanonical.graph (fun i => 2*u i)
        (fun i => by change 0<2*u i; have := hu i; omega) ≃g starPathGraph n) := by
  classical
  have hn : ∀ i,0<n i := fun i => by have := hmin i; omega
  obtain ⟨j,hj,hrest⟩ := star_matching_unique_odd n hn P
  let e : Fin (k+1) ≃ Fin (k+1) := Equiv.swap 0 j
  let m := n ∘ e
  have hm : ∀ i,0<m i := fun i => hn (e i)
  let q := canonicalArmOrders m
  have hqpos : ∀ i,0<q i := canonicalArmOrders_pos m hm
  have he0 : e 0 = j := Equiv.swap_apply_left 0 j
  have heven : ∀ i,q i % 2 = 0 := by
    intro i
    induction i using Fin.cases with
    | zero =>
      change (n (e 0)+1)%2 = 0
      rw [he0]
      omega
    | succ i =>
      change n (e i.succ)%2 = 0
      apply hrest
      intro h
      have hh : e i.succ = e 0 := h.trans he0.symm
      have hh' := e.injective hh
      exact Fin.succ_ne_zero i hh'
  have hqmin : ∀ i,4 ≤ q i := by
    intro i
    have he := heven i
    induction i using Fin.cases with
    | zero =>
      change 4 ≤ n (e 0)+1
      have := hmin (e 0)
      omega
    | succ i =>
      change 4 ≤ n (e i.succ)
      have := hmin (e i.succ)
      change n (e i.succ)%2=0 at he
      omega
  let u := fun i => q i/2
  have hu : ∀ i,2≤u i := fun i => by have := hqmin i; dsimp [u]; omega
  have hcast : ∀ i,q i=2*u i := fun i => by have := heven i; dsimp [u]; omega
  let C := SpiderCanonical.castIso q (fun i=>2*u i) hqpos
    (fun i => by change 0<2*u i; have := hu i; omega) hcast
  exact ⟨u,hu,⟨C.symm.trans ((starCanonicalIso m hm).symm.trans (starPathReindexIso n e))⟩⟩

/-- Matching-compatible three/four spiders have actual balanced alpha labelings.
The parity needed by the canonical constructors is proved, not assumed. -/
theorem matched_spider_balanced_alpha {k : ℕ} (hk : k=2 ∨ k=3)
    (n : Fin (k+1) → ℕ) (hmin : ∀ i,3 ≤ n i)
    (P : ValleyPerfectPairing (starPathGraph n)) :
    ∃ t, ∃ F : AlphaLabeling (starPathGraph n) t, 2*F.cut=t+1 := by
  obtain ⟨u,hu,⟨E⟩⟩ := matched_spider_even_packets n hmin P
  rcases hk with rfl | rfl
  · have hp : ∀ i,0<u i := fun i => by have := hu i; omega
    obtain ⟨F,hF⟩ := SpiderAlphaSmall.three_canonical_balanced u hp
    exact ⟨_,F.pullback E.symm,hF⟩
  · obtain ⟨F,hF⟩ := SpiderAlphaSmall.four_canonical_balanced u hu
    exact ⟨_,F.pullback E.symm,hF⟩

/-- The same result on the literal canonical graph returned by classification. -/
theorem matched_canonical_spider_balanced_alpha {k : ℕ} (hk : k=2 ∨ k=3)
    (n : Fin (k+1) → ℕ) (hn : ∀ i,0<n i) (hmin : ∀ i,3 ≤ n i)
    (P : ValleyPerfectPairing
      (SpiderCanonical.graph (canonicalArmOrders n) (canonicalArmOrders_pos n hn))) :
    ∃ t, ∃ F : AlphaLabeling
      (SpiderCanonical.graph (canonicalArmOrders n) (canonicalArmOrders_pos n hn)) t,
      2*F.cut=t+1 := by
  let E := starCanonicalIso n hn
  obtain ⟨t,F,hF⟩ := matched_spider_balanced_alpha hk n hmin (pairingPullback P E)
  exact ⟨t,F.pullback E.symm,hF⟩

end ExactPath.TreeBranchPattern
