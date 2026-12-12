import ExactPath.ValleyTransferMargin

namespace ExactPath

theorem margin_halfWidthInterval_trunk_terminal (m e r : ℕ) (hp : 0 < e) (hr : r ≤ (e+1)/2+m) (ss : List TrunkArmStep) (L U : ℤ)
    (hi : MarginHalfWidthInterval m (ss.map (fun s => s.sideLength/2) ++ [r]) L U)
    (hg : TrunkHalfSlackGuards m ss) : PathChainInterval (trunkPieces ss ++ [ChainPathPiece.exterior e hp]) L U := by
  induction ss generalizing L U with
  | nil =>
    obtain ⟨hL,hU,_⟩ := hi
    change 0 ≤ L ∧ U < ((e+1)/2 : ℕ) ∧ True
    exact ⟨by omega,by omega,trivial⟩
  | cons s ss ih =>
    obtain ⟨hL,hU,htail⟩ := hi
    dsimp only at hU htail
    have hrest : TrunkHalfSlackGuards m ss := fun t ht => hg t (by simp [ht])
    have hind := ih _ _ htail hrest
    have hd : (s.sideLength+1+1)/2-1 = s.sideLength/2 := by omega
    have hu : U < ((s.sideLength+1+1)/2 : ℕ) := by omega
    have hside : PathChainInterval (ChainPathPiece.sideArm s.sideLength :: trunkPieces ss ++ [ChainPathPiece.exterior e hp]) L U := by
      change 0 ≤ L ∧ U < ((s.sideLength+1+1)/2 : ℕ) ∧ _
      refine ⟨by omega,hu,?_⟩
      simpa only [ChainPathPiece.sideArm, hd, ↓reduceIte] using hind
    have hs := hg s (by simp)
    by_cases he : s.trunkLength=1
    · simpa [trunkPieces,TrunkArmStep.pieces,trunkConnectorPieces,he,List.append_assoc] using hside
    · have hc : U < ((s.trunkLength-1+1)/2 : ℕ) := by
        have hp := s.trunkPositive
        have hh := hs.resolve_left he
        omega
      simpa [trunkPieces,TrunkArmStep.pieces,trunkConnectorPieces,he,
        PathChainInterval,ChainPathPiece.connector,List.append_assoc] using
        (show 0 ≤ L ∧ U < ((s.trunkLength-1+1)/2 : ℕ) ∧
          PathChainInterval (ChainPathPiece.sideArm s.sideLength :: trunkPieces ss ++ [ChainPathPiece.exterior e hp]) L U from
          ⟨by omega,hc,hside⟩)


/-- The largest-scale valley construction with both exterior paths present.
The final auxiliary half-width is purely numerical, used to certify the
right exterior; it adds no vertices or edges to the constructed graph. -/
theorem valley_trunk_exteriors_alpha (m d left right r : ℕ)
    (hl : 0 < left) (hr : 0 < right) (ss : List TrunkArmStep)
    (hv : ValleyHalfWidths (d/2) (ss.map (fun s => s.sideLength/2) ++ [r]))
    (hg : TrunkHalfSlackGuards m ss)
    (hleft : d/2 ≤ (left+1)/2+m) (hright : r ≤ (right+1)/2+m)
    (hmin : ∀ k ∈ d/2 :: (ss.map (fun s => s.sideLength/2) ++ [r]),
      (trunkPieces ss).length+2*m+5 ≤ k) :
    Alpha (attachExterior
      (prescribedTrunk (plantJunction (initialExterior left hl) d) ss) right hr).graph := by
  obtain ⟨L,U,hw,hi⟩ := valley_margin_halfWidth_interval m (d/2) ((trunkPieces ss).length+3)
    (ss.map (fun s => s.sideLength/2) ++ [r]) hv
    (by intro k hk; have hh := hmin k hk; omega)
  obtain ⟨hL,hU,htail⟩ := hi
  have hLU : L ≤ U := by omega
  have hUn : 0 ≤ U := by omega
  have hLn : 0 ≤ L := by omega
  have hLc : (L.toNat:ℤ)=L := Int.toNat_of_nonneg hLn
  have hUc : (U.toNat:ℤ)=U := Int.toNat_of_nonneg hUn
  let ps := ChainPathPiece.sideArm d :: trunkPieces ss ++ [ChainPathPiece.exterior right hr]
  have hcert : PathChainInterval (ChainPathPiece.exterior left hl :: ps) L U := by
    change 0 ≤ L ∧ U < ((left+1)/2 : ℕ) ∧ PathChainInterval ps L U
    refine ⟨by omega,by omega,?_⟩
    change 0 ≤ L ∧ U < ((d+1+1)/2 : ℕ) ∧ _
    refine ⟨by omega,by omega,?_⟩
    have hd : (d+1+1)/2-1=d/2 := by omega
    simpa only [ChainPathPiece.sideArm, hd, ↓reduceIte] using
      margin_halfWidthInterval_trunk_terminal m right r hr hright ss _ _ htail hg
  have ha : Alpha (assemblePathChain (initialExterior left hl) ps).graph := by
    apply exterior_chain_alpha_of_range_interval left hl ps L.toNat U.toNat
    · intro t htL htU
      apply PathChainInterval.ranges _ L U hcert t <;> omega
    · simp only [ps,List.length_cons,List.length_append,List.length_nil]
      omega
  change Alpha (assemblePathChain (plantJunction (initialExterior left hl) d)
    (trunkPieces ss ++ [ChainPathPiece.exterior right hr])).graph at ha
  rw [assemblePathChain_append] at ha
  rw [← prescribedTrunk_eq_partition] at ha
  exact ha

/-- Physical two-exterior version with only the original valley and its last
arm guard: the auxiliary terminal width is constructed, not assumed. -/
theorem valley_trunk_exteriors_alpha_of_last_guard (m d left right : ℕ)
    (hl : 0 < left) (hr : 0 < right) (ss : List TrunkArmStep)
    (hv : ValleyHalfWidths (d/2) (ss.map (fun s => s.sideLength/2)))
    (hg : TrunkHalfSlackGuards m ss)
    (hleft : d/2 ≤ (left+1)/2+m)
    (hright : (d/2 :: ss.map (fun s => s.sideLength/2)).getLast (by simp) ≤ (right+1)/2+m)
    (hmin : ∀ k ∈ d/2 :: ss.map (fun s => s.sideLength/2),
      (trunkPieces ss).length+2*m+5 ≤ k) :
    Alpha (attachExterior
      (prescribedTrunk (plantJunction (initialExterior left hl) d) ss) right hr).graph := by
  apply valley_trunk_exteriors_alpha m d left right _ hl hr ss
    (hv.append_last _ _) hg hleft hright
  intro k hk
  have hlast := List.getLast_mem (show d/2 :: ss.map (fun s => s.sideLength/2) ≠ [] by simp)
  simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hk
  rcases hk with hk | hk | hk
  · exact hmin k (by simp [hk])
  · exact hmin k (by simp [hk])
  · subst k
    exact hmin _ hlast

end ExactPath
