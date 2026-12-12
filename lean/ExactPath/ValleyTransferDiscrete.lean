import ExactPath.ValleyQuotient

namespace ExactPath

/-- Half-width valley shape: increasing suffix, preceded by any number of
nonincreasing steps. The list records successive side-arm half-lengths. -/
inductive ValleyHalfWidths : ℕ → List ℕ → Prop
  | rising (h : ℕ) (hs : List ℕ) (hm : List.Pairwise (· ≤ ·) (h :: hs)) :
      ValleyHalfWidths h hs
  | descending {h k : ℕ} {ks : List ℕ} (hk : k ≤ h)
      (tail : ValleyHalfWidths k ks) : ValleyHalfWidths h (k :: ks)

/-- Strict integer interval at every arm, including its reflected output. -/
def HalfWidthInterval : List ℕ → ℤ → ℤ → Prop
  | [], _, _ => True
  | h :: hs, L, U => 1 ≤ L ∧ U < h ∧
      HalfWidthInterval hs ((h:ℤ)-U) ((h:ℤ)-L)

/-- Any increasing ray transports every initial interval in its first width. -/
theorem increasing_halfWidth_interval (h : ℕ) (hs : List ℕ) (L U : ℤ)
    (hm : List.Pairwise (· ≤ ·) (h :: hs)) (hL : 1 ≤ L) (hU : U < h) :
    HalfWidthInterval (h :: hs) L U := by
  induction hs generalizing h L U with
  | nil => exact ⟨hL,hU,trivial⟩
  | cons k ks ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hm
    have hhk : h ≤ k := hhead k (by simp)
    refine ⟨hL,hU,?_⟩
    apply ih k _ _ htail <;> omega

/-- A valley has a whole integer interval of any prescribed width below its
minimum minus two. This solves both directions with one left-to-right seed. -/
theorem valley_halfWidth_interval (h B : ℕ) (hs : List ℕ)
    (hv : ValleyHalfWidths h hs)
    (hmin : ∀ k ∈ h :: hs, B+2 ≤ k) :
    ∃ L U : ℤ, U-L=B ∧ HalfWidthInterval (h :: hs) L U := by
  induction hv with
  | rising h hs hm =>
    have hh := hmin h (by simp)
    refine ⟨1,(B:ℤ)+1,by omega,?_⟩
    apply increasing_halfWidth_interval h hs _ _ hm <;> omega
  | @descending h k ks hk hv ih =>
    have ht : ∀ a ∈ k :: ks, B+2 ≤ a := by
      intro a ha
      exact hmin a (by simp only [List.mem_cons] at ha ⊢; tauto)
    obtain ⟨L,U,hw,hint⟩ := ih ht
    obtain ⟨hL,hU,htail⟩ := hint
    refine ⟨(h:ℤ)-U,(h:ℤ)-L,by omega,?_⟩
    refine ⟨by omega,by omega,?_⟩
    convert (show HalfWidthInterval (k :: ks) L U from ⟨hL,hU,htail⟩) using 1 <;> ring

/-- Every connector guards its following arm. Both-arm guards in the geometric
hypothesis imply this weaker condition. Unit connectors have no interior. -/
def TrunkHalfGuards (ss : List TrunkArmStep) : Prop :=
  ∀ s ∈ ss, s.trunkLength = 1 ∨ s.sideLength/2 ≤ s.trunkLength/2

/-- Convert exact arm intervals to the actual connector/arm path partition.
This handles both parities; no endpoint theorem exclusions are assumed. -/
theorem halfWidthInterval_trunkPieces (ss : List TrunkArmStep) (L U : ℤ)
    (hi : HalfWidthInterval (ss.map (fun s => s.sideLength/2)) L U)
    (hg : TrunkHalfGuards ss) : PathChainInterval (trunkPieces ss) L U := by
  induction ss generalizing L U with
  | nil => trivial
  | cons s ss ih =>
    obtain ⟨hL,hU,htail⟩ := hi
    dsimp only at hU htail
    have hrest : TrunkHalfGuards ss := fun t ht => hg t (by simp [ht])
    have hind := ih _ _ htail hrest
    have hd : (s.sideLength+1+1)/2-1 = s.sideLength/2 := by omega
    have hu : U < ((s.sideLength+1+1)/2 : ℕ) := by omega
    have hside : PathChainInterval (ChainPathPiece.sideArm s.sideLength :: trunkPieces ss) L U := by
      change 0 ≤ L ∧ U < ((s.sideLength+1+1)/2 : ℕ) ∧ _
      refine ⟨by omega,hu,?_⟩
      simpa only [ChainPathPiece.sideArm, hd, ↓reduceIte] using hind
    have hs := hg s (by simp)
    by_cases he : s.trunkLength=1
    · simpa [trunkPieces,TrunkArmStep.pieces,trunkConnectorPieces,he] using hside
    · have hc : U < ((s.trunkLength-1+1)/2 : ℕ) := by
        have hp := s.trunkPositive
        have hh := hs.resolve_left he
        omega
      simpa [trunkPieces,TrunkArmStep.pieces,trunkConnectorPieces,he,
        PathChainInterval,ChainPathPiece.connector] using
        (show 0 ≤ L ∧ U < ((s.trunkLength-1+1)/2 : ℕ) ∧
          PathChainInterval (ChainPathPiece.sideArm s.sideLength :: trunkPieces ss) L U from
          ⟨by omega,hc,hside⟩)

/-- Unconditional finite valley-family quotient theorem. All arms can have
either parity. A fixed minimum half-width bound pays for every forbidden
midpoint; guards are numerical inequalities on physical connector lengths. -/
theorem valley_trunk_alpha (d : ℕ) (ss : List TrunkArmStep)
    (hv : ValleyHalfWidths (d/2) (ss.map (fun s => s.sideLength/2)))
    (hg : TrunkHalfGuards ss)
    (hmin : ∀ k ∈ d/2 :: ss.map (fun s => s.sideLength/2),
      (trunkPieces ss).length+3 ≤ k) :
    Alpha (prescribedTrunk (initialSideArm d) ss).graph := by
  obtain ⟨L,U,hw,hi⟩ := valley_halfWidth_interval (d/2) ((trunkPieces ss).length+1)
    (ss.map (fun s => s.sideLength/2)) hv (by simpa [Nat.add_assoc] using hmin)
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
    simpa only [ChainPathPiece.sideArm, hd, ↓reduceIte] using halfWidthInterval_trunkPieces ss _ _ htail hg
  rw [prescribedTrunk_eq_partition]
  apply sideArm_chain_alpha_of_interval_certificate d (trunkPieces ss) L.toNat U.toNat
  · simpa only [hLc,hUc] using hcert
  · omega

/-- Duplicating the last half-width preserves the valley. This supplies the
auxiliary numerical terminal bound used for exterior-path constructions. -/
theorem ValleyHalfWidths.append_last (h : ℕ) (hs : List ℕ)
    (hv : ValleyHalfWidths h hs) :
    ValleyHalfWidths h (hs ++ [(h :: hs).getLast (by simp)]) := by
  induction hv with
  | rising h hs hm =>
    apply ValleyHalfWidths.rising
    change List.Pairwise (· ≤ ·) ((h :: hs) ++ [(h :: hs).getLast (by simp)])
    apply List.pairwise_append.mpr
    refine ⟨hm,by simp,?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst b
    exact hm.rel_getLast ha
  | @descending h k ks hk hv ih =>
    simpa only [List.cons_append,List.getLast_cons] using ValleyHalfWidths.descending hk ih

/-- Monotone rounding (including halving and rounding down) preserves valleys. -/
theorem ValleyHalfWidths.map (h : ℕ) (hs : List ℕ) (hv : ValleyHalfWidths h hs)
    (f : ℕ → ℕ) (hf : Monotone f) : ValleyHalfWidths (f h) (hs.map f) := by
  induction hv with
  | rising h hs hm =>
    apply ValleyHalfWidths.rising
    exact List.pairwise_map.mpr (hm.imp (fun hab => hf hab))
  | descending hk hv ih => exact ValleyHalfWidths.descending (hf hk) ih

end ExactPath
