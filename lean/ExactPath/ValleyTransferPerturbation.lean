import ExactPath.ValleyTransferMargin

namespace ExactPath

/-- Bounded, possibly nonmonotone rounding errors preserve the whole interval
when the reference margin pays for their accumulated sum. -/
theorem marginHalfWidthInterval_perturb (m M E c : ℕ)
    (hs ks : List ℕ) (L U L' U' : ℤ)
    (hc : List.Forall₂ (fun (h k : ℕ) => |(h:ℤ)-(k:ℤ)| ≤ (c:ℤ)) hs ks)
    (hi : MarginHalfWidthInterval M hs L U)
    (hbudget : m+E+ks.length*c ≤ M)
    (hLerr : |L-L'| ≤ E) (hUerr : |U-U'| ≤ E) :
    MarginHalfWidthInterval m ks L' U' := by
  induction hc generalizing E L U L' U' with
  | nil => trivial
  | @cons h k hs ks hclose htail ih =>
    obtain ⟨hL,hU,hrest⟩ := hi
    obtain ⟨heL1,heL2⟩ := abs_le.mp hLerr
    obtain ⟨heU1,heU2⟩ := abs_le.mp hUerr
    obtain ⟨hc1,hc2⟩ := abs_le.mp hclose
    have hb : m+E+c ≤ M := by
      simp only [List.length_cons] at hbudget
      nlinarith
    refine ⟨by omega,by omega,?_⟩
    apply ih (E+c) _ _ _ _ hrest
    · simp only [List.length_cons] at hbudget
      nlinarith
    · apply abs_le.mpr
      constructor <;> push_cast <;> omega
    · apply abs_le.mpr
      constructor <;> push_cast <;> omega

/-- An integer vector need not itself be a valley. Bounded errors from any
valley are harmless once its minimum pays for their cumulative error. -/
theorem perturbed_valley_interval (m c B h : ℕ) (hs ks : List ℕ)
    (hv : ValleyHalfWidths h hs)
    (hc : List.Forall₂ (fun (a b : ℕ) => |(a:ℤ)-(b:ℤ)| ≤ (c:ℤ)) (h :: hs) ks)
    (hmin : ∀ a ∈ h :: hs, B+2*(m+ks.length*c)+2 ≤ a) :
    ∃ L U : ℤ, U-L=B ∧ MarginHalfWidthInterval m ks L U := by
  obtain ⟨L,U,hw,hi⟩ := valley_margin_halfWidth_interval (m+ks.length*c) h B hs hv hmin
  refine ⟨L,U,hw,?_⟩
  apply marginHalfWidthInterval_perturb m (m+ks.length*c) 0 c (h :: hs) ks L U L U hc hi
  · omega
  · simp
  · simp

/-- Actual alpha labeling from bounded perturbations of numerical valley
half-widths. No exact valley assumption on the actual arm lengths occurs. -/
theorem perturbed_valley_trunk_alpha (m c d h : ℕ) (ss : List TrunkArmStep) (hs : List ℕ)
    (hv : ValleyHalfWidths h hs)
    (hc : List.Forall₂ (fun (a b : ℕ) => |(a:ℤ)-(b:ℤ)| ≤ (c:ℤ))
      (h :: hs) (d/2 :: ss.map (fun s => s.sideLength/2)))
    (hg : TrunkHalfSlackGuards m ss)
    (hmin : ∀ a ∈ h :: hs,
      (trunkPieces ss).length+1+2*(m+(ss.length+1)*c)+2 ≤ a) :
    Alpha (prescribedTrunk (initialSideArm d) ss).graph := by
  obtain ⟨L,U,hw,hi⟩ := perturbed_valley_interval m c ((trunkPieces ss).length+1) h hs
    (d/2 :: ss.map (fun s => s.sideLength/2)) hv hc (by simpa using hmin)
  obtain ⟨hL,hU,htail⟩ := hi
  have hLU : L ≤ U := by omega
  have hUn : 0 ≤ U := by omega
  have hLn : 0 ≤ L := by omega
  have hLc : (L.toNat:ℤ)=L := Int.toNat_of_nonneg hLn
  have hUc : (U.toNat:ℤ)=U := Int.toNat_of_nonneg hUn
  have hcert : PathChainInterval (ChainPathPiece.sideArm d :: trunkPieces ss) L U := by
    change 0 ≤ L ∧ U < ((d+1+1)/2 : ℕ) ∧ _
    refine ⟨by omega,by omega,?_⟩
    have hd : (d+1+1)/2-1=d/2 := by omega
    simpa only [ChainPathPiece.sideArm, hd, ↓reduceIte] using
      margin_halfWidthInterval_trunkPieces m ss _ _ htail hg
  rw [prescribedTrunk_eq_partition]
  apply sideArm_chain_alpha_of_interval_certificate d (trunkPieces ss) L.toNat U.toNat
  · simpa only [hLc,hUc] using hcert
  · omega

end ExactPath
