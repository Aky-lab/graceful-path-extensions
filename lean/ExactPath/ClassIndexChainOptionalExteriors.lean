import ExactPath.ClassIndexChainUniversalPath

namespace ExactPath

/-- Half-length of the last odd side arm (the initial arm for an empty tail). -/
def trunkLastHalf : ℕ → List TrunkArmStep → ℕ
  | h, [] => h
  | _, s :: ss => trunkLastHalf (s.sideLength/2) ss

/-- The final index remains at most the half-length of the last side arm. -/
theorem monotone_trunk_final_bound (h t : ℕ) (ss : List TrunkArmStep)
    (hm : MonotoneOddTrunk h ss) (ht : t ≤ h) :
    trunkFinalIndex ss t ≤ trunkLastHalf h ss := by
  induction ss generalizing h t with
  | nil => exact ht
  | cons s ss ih =>
    obtain ⟨h', harm, _, _, htail⟩ := hm
    have hd : s.sideLength/2=h' := by omega
    simp only [trunkFinalIndex, trunkLastHalf, hd]
    exact ih h' _ htail (Nat.sub_le _ _)

/-- Width zero denotes an absent left exterior; otherwise its physical length
is twice its width. The initial side arm has edge length `2*h+1`. -/
def optionalLeftTrunkRoot (leftWidth h : ℕ) : ChainRoot :=
  if hl : leftWidth=0 then initialSideArm (2*h+1)
  else plantJunction (initialExterior (2*leftWidth) (by omega)) (2*h+1)

/-- Width zero denotes no right exterior; positive width means an exterior
path of the indicated even edge length. -/
def optionalRightTrunkRoot (R : ChainRoot) (rightWidth : ℕ) : ChainRoot :=
  if hr : rightWidth=0 then R
  else attachExterior R (2*rightWidth) (by omega)

/-- All four present/absent exterior cases are represented explicitly. -/
def monotoneTrunkWithOptionalExteriors (h leftWidth rightWidth : ℕ)
    (ss : List TrunkArmStep) : ChainRoot :=
  optionalRightTrunkRoot (prescribedTrunk (optionalLeftTrunkRoot leftWidth h) ss) rightWidth

 theorem optionalLeftTrunkRoot_indexing (leftWidth h : ℕ) :
    ∃ a b, ∃ F : AlphaIndexing (optionalLeftTrunkRoot leftWidth h).graph a b,
      classDeficit (F.vertex (optionalLeftTrunkRoot leftWidth h).root) = h := by
  have hside := oddArm_allowed h 0 (by omega)
  by_cases hl : leftWidth=0
  · rw [optionalLeftTrunkRoot, dif_pos hl]
    obtain ⟨F, _, hfirst, _⟩ := exists_path_ports ((2*h+1)+1) 0 hside
    refine ⟨_, _, F, ?_⟩
    change classDeficit (F.vertex (pathFirst hside.pos)) = h
    rw [hfirst]
    omega
  · rw [optionalLeftTrunkRoot, dif_neg hl]
    have hleft : AllowedPathEndpoint (2*leftWidth) 0 :=
      evenConnector_allowed leftWidth 0 0 (by omega) (by omega)
    obtain ⟨F, _, _, hlast⟩ := exists_path_ports (2*leftWidth) 0 hleft
    obtain ⟨A, B, Q, hQ⟩ := append_reflecting_sideArm F (pathLast hleft.pos)
      (2*h+1) 0 hside hlast
    refine ⟨A, B, Q, ?_⟩
    change classDeficit (Q.vertex (.inr (pathFirst hside.pos))) = h
    rw [hQ]
    omega

/-- The full stated monotone family, with either, both, or neither exterior
path present. The left even exterior has no lower bound beyond positivity
when present. The right exterior, if present, has at least `2*(h_last+1)`
edges. No additional source hypothesis is needed. -/
theorem monotone_odd_trunk_optional_exteriors_alpha
    (h leftWidth rightWidth : ℕ) (ss : List TrunkArmStep)
    (hm : MonotoneOddTrunk h ss)
    (hright : rightWidth=0 ∨ trunkLastHalf h ss+1 ≤ rightWidth) :
    Alpha (monotoneTrunkWithOptionalExteriors h leftWidth rightWidth ss).graph := by
  obtain ⟨a, b, F, hF⟩ := optionalLeftTrunkRoot_indexing leftWidth h
  have htests : PathChainTests (trunkPieces ss) h :=
    (trunk_tests_iff_partition _ _).mpr (monotone_odd_trunk_tests h h ss hm le_rfl)
  obtain ⟨A, B, Q, hQ⟩ := assemblePathChain_indexing (optionalLeftTrunkRoot leftWidth h)
    (trunkPieces ss) F hF htests
  rw [trunkFinalIndex_partition] at hQ
  unfold monotoneTrunkWithOptionalExteriors
  rw [prescribedTrunk_eq_partition]
  by_cases hr : rightWidth=0
  · rw [optionalRightTrunkRoot, dif_pos hr]
    exact Q.alpha
  · rw [optionalRightTrunkRoot, dif_neg hr]
    have hbound := hright.resolve_left hr
    have ht : AllowedPathEndpoint (2*rightWidth) (trunkFinalIndex ss h) :=
      evenConnector_allowed rightWidth (trunkLastHalf h ss) _ hbound
        (monotone_trunk_final_bound h h ss hm le_rfl)
    obtain ⟨C, D, T, _⟩ := append_transmitting_path Q
      (assemblePathChain (optionalLeftTrunkRoot leftWidth h) (trunkPieces ss)).root
      (2*rightWidth) (trunkFinalIndex ss h) ht hQ
    exact T.alpha

end ExactPath
