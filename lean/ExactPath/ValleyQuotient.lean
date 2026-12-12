import ExactPath.ValleyTransfer

namespace ExactPath

/-- Range conditions only: this predicate deliberately omits all forbidden
midpoint tests. They will be avoided simultaneously by counting seeds. -/
def PathChainRanges : List ChainPathPiece → ℕ → Prop
  | [], _ => True
  | p :: ps, t => t < (p.order+1)/2 ∧ PathChainRanges ps (p.nextIndex t)

/-- Reflection is injective on the physical interval; truncation outside that
interval is never used in the counting argument. -/
theorem ChainPathPiece.nextIndex_injOn (p : ChainPathPiece) :
    Set.InjOn p.nextIndex {t | t < (p.order+1)/2} := by
  intro a ha b hb hab
  simp only [ChainPathPiece.nextIndex] at hab
  split at hab
  · simp only [Set.mem_setOf_eq] at ha hb
    omega
  · exact hab

/-- One forbidden midpoint per path piece suffices: any finite collection of
more seeds than pieces, all satisfying only the range constraints, contains
an actual seed passing the endpoint theorem at every piece. -/
theorem pathChainTests_of_many_range_seeds (ps : List ChainPathPiece)
    (seeds : Finset ℕ) (hrange : ∀ t ∈ seeds, PathChainRanges ps t)
    (hcard : ps.length < seeds.card) : ∃ t ∈ seeds, PathChainTests ps t := by
  classical
  induction ps generalizing seeds with
  | nil =>
    obtain ⟨t,ht⟩ := Finset.card_pos.mp hcard
    exact ⟨t,ht,trivial⟩
  | cons p ps ih =>
    let bad := seeds.filter (fun t => ¬AllowedPathEndpoint p.order t)
    let good := seeds \ bad
    have hbad : bad.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      obtain ⟨has, han⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbs, hbn⟩ := Finset.mem_filter.mp hb
      have har := (hrange a has).1
      have hbr := (hrange b hbs).1
      unfold AllowedPathEndpoint at han hbn
      omega
    have hgood (t) (ht : t ∈ good) : t ∈ seeds ∧ AllowedPathEndpoint p.order t := by
      obtain ⟨hs,hb⟩ := Finset.mem_sdiff.mp ht
      refine ⟨hs, ?_⟩
      by_contra hn
      exact hb (Finset.mem_filter.mpr ⟨hs,hn⟩)
    have hcover : seeds.card ≤ good.card + bad.card := by
      have hs : seeds ⊆ good ∪ bad := by
        intro t ht
        by_cases hb : t ∈ bad
        · exact Finset.mem_union_right _ hb
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ht,hb⟩)
      exact (Finset.card_le_card hs).trans (Finset.card_union_le good bad)
    let next := good.image p.nextIndex
    have hncard : next.card = good.card := by
      apply Finset.card_image_iff.mpr
      intro a ha b hb he
      exact p.nextIndex_injOn (hrange a (hgood a ha).1).1
        (hrange b (hgood b hb).1).1 he
    have hnrange : ∀ t ∈ next, PathChainRanges ps t := by
      intro t ht
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
      exact (hrange s (hgood s hs).1).2
    have hnlarge : ps.length < next.card := by
      simp only [List.length_cons] at hcard
      omega
    obtain ⟨u,hu,htest⟩ := ih next hnrange hnlarge
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
    exact ⟨t,(hgood t ht).1,(hgood t ht).2,htest⟩

/-- A genuine alpha labeling of the finite glued graph, obtained from purely
numerical range conditions on a wide interval. No labeling or midpoint-
avoidance provider occurs among the assumptions. -/
theorem exterior_chain_alpha_of_range_interval (length : ℕ) (hpos : 0 < length)
    (ps : List ChainPathPiece) (L U : ℕ)
    (hrange : ∀ t, L ≤ t → t ≤ U →
      PathChainRanges (ChainPathPiece.exterior length hpos :: ps) t)
    (hwidth : ps.length+1 < U+1-L) :
    Alpha (assemblePathChain (initialExterior length hpos) ps).graph := by
  have hc : (ChainPathPiece.exterior length hpos :: ps).length < (Finset.Icc L U).card := by
    simpa [Nat.card_Icc] using hwidth
  obtain ⟨t,ht,htests⟩ := pathChainTests_of_many_range_seeds
    (ChainPathPiece.exterior length hpos :: ps) (Finset.Icc L U)
    (fun t ht => hrange t (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2) hc
  obtain ⟨hfirst,hrest⟩ := htests
  exact exterior_chain_alpha length t ps hfirst hrest

/-- The same construction starting at a side arm, with neither a left
exterior nor an initial indexing supplied by the caller. -/
theorem sideArm_chain_alpha_of_range_interval (d : ℕ)
    (ps : List ChainPathPiece) (L U : ℕ)
    (hrange : ∀ t, L ≤ t → t ≤ U →
      PathChainRanges (ChainPathPiece.sideArm d :: ps) t)
    (hwidth : ps.length+1 < U+1-L) :
    Alpha (assemblePathChain (initialSideArm d) ps).graph := by
  have hc : (ChainPathPiece.sideArm d :: ps).length < (Finset.Icc L U).card := by
    simpa [Nat.card_Icc] using hwidth
  obtain ⟨t,ht,htests⟩ := pathChainTests_of_many_range_seeds
    (ChainPathPiece.sideArm d :: ps) (Finset.Icc L U)
    (fun t ht => hrange t (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2) hc
  obtain ⟨hfirst,hrest⟩ := htests
  apply sideArm_chain_alpha d t ps hfirst
  simpa using hrest

/-- Entire signed interval propagated by exact reflection. This is a finite
arithmetic certificate, with no quantification over labelings or seed choices. -/
def PathChainInterval : List ChainPathPiece → ℤ → ℤ → Prop
  | [], _, _ => True
  | p :: ps, L, U =>
      0 ≤ L ∧ U < ((p.order+1)/2 : ℕ) ∧
      if p.sameTip then
        PathChainInterval ps (((p.order+1)/2-1 : ℕ)-U) (((p.order+1)/2-1 : ℕ)-L)
      else PathChainInterval ps L U

/-- The signed interval calculation implies all the natural range tests. -/
theorem PathChainInterval.ranges (ps : List ChainPathPiece) (L U : ℤ)
    (h : PathChainInterval ps L U) (t : ℕ) (hl : L ≤ t) (hu : (t:ℤ) ≤ U) :
    PathChainRanges ps t := by
  induction ps generalizing L U t with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨hL,hU,htail⟩ := h
    have ht : t < (p.order+1)/2 := by omega
    refine ⟨ht,?_⟩
    cases he : p.sameTip
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at htail
      simpa [ChainPathPiece.nextIndex, he] using ih L U htail t hl hu
    · simp only [he, ↓reduceIte] at htail
      have ht' : t ≤ (p.order+1)/2-1 := by omega
      have hcast : ((p.nextIndex t : ℕ):ℤ) = ((p.order+1)/2-1 : ℕ)-t := by
        simp only [ChainPathPiece.nextIndex, he, ↓reduceIte]
        exact Int.natCast_sub ht'
      apply ih _ _ htail (p.nextIndex t) <;> rw [hcast] <;> omega

/-- Closed, purely arithmetic sufficient condition for an actual quotient
alpha labeling. Connector pieces and side pieces may have arbitrary parity. -/
theorem sideArm_chain_alpha_of_interval_certificate (d : ℕ)
    (ps : List ChainPathPiece) (L U : ℕ)
    (hinterval : PathChainInterval (ChainPathPiece.sideArm d :: ps) L U)
    (hwidth : ps.length+1 < U+1-L) :
    Alpha (assemblePathChain (initialSideArm d) ps).graph := by
  apply sideArm_chain_alpha_of_range_interval d ps L U ?_ hwidth
  intro t hl hu
  exact PathChainInterval.ranges _ _ _ hinterval t (by exact_mod_cast hl) (by exact_mod_cast hu)

end ExactPath
