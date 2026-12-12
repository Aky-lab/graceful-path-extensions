import ExactPath.IntervalExperimentNormalization

/-! Literal endpoint and multiplicity invariants of the recursive experiment. -/
namespace ExactPath.IntervalExperiment
set_option maxHeartbeats 0

/-- Every listed pair is an actual ordered edge on the claimed rank set. -/
def Bounded (n : ℕ) (es : Order) : Prop :=
  ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n

/-- A candidate joins one rank in the inserted block to one rank outside it. -/
theorem cuts_bounds {outer : Order} {size : ℕ} {cut : Cut}
    (h : cut ∈ cuts outer size) :
    cut.gap ≤ outer.length+1 ∧
    ∃ j q, j < size ∧ q < outer.length+1+size ∧
      ¬(cut.gap ≤ q ∧ q < cut.gap+size) ∧
      cut.bridge = orientEdge (cut.gap+j,q) := by
  simp only [cuts, List.mem_flatMap, List.mem_range] at h
  obtain ⟨gap,hgap,h⟩ := h
  split at h
  swap
  · simp at h
  simp only [List.mem_flatMap, List.mem_range] at h
  obtain ⟨j,hj,h⟩ := h
  simp only [List.mem_map] at h
  obtain ⟨e,he,hcut⟩ := h
  cases hcut
  simp only [bridgeCandidates, List.mem_map, List.mem_filter, decide_eq_true_eq] at he
  obtain ⟨q,⟨_,hq⟩,rfl⟩ := he
  dsimp only at *
  refine ⟨by omega,j,q.toNat,hj,?_,?_,rfl⟩
  · omega
  · omega

@[simp] theorem raiseRank_strictMono (size gap : ℕ) : StrictMono (raiseRank size gap) := by
  intro a b hab
  unfold raiseRank
  split <;> split <;> omega

theorem raiseRank_injective (size gap : ℕ) : Function.Injective (raiseRank size gap) :=
  (raiseRank_strictMono size gap).injective

theorem raiseRank_bounds {size gap rank n : ℕ} (hr : rank<n) :
    raiseRank size gap rank < n+size := by
  unfold raiseRank
  split <;> omega

theorem raiseRank_outside (size gap rank : ℕ) :
    ¬(gap ≤ raiseRank size gap rank ∧ raiseRank size gap rank < gap+size) := by
  unfold raiseRank
  split <;> omega

theorem raised_bounded {outer : Order} {n : ℕ} (h : Bounded n outer) (size gap : ℕ) :
    Bounded (n+size) (raised outer size gap) := by
  intro e he
  simp only [raised, List.mem_map] at he
  obtain ⟨a,ha,rfl⟩ := he
  exact ⟨raiseRank_strictMono size gap (h a ha).1, raiseRank_bounds (h a ha).2⟩

theorem raised_nodup {outer : Order} (h : outer.Nodup) (size gap : ℕ) :
    (raised outer size gap).Nodup := by
  apply h.map
  intro a b hab
  exact Prod.ext (raiseRank_injective size gap (congrArg Prod.fst hab))
    (raiseRank_injective size gap (congrArg Prod.snd hab))

theorem raised_outside {outer : Order} {size gap : ℕ} {e : Edge}
    (he : e ∈ raised outer size gap) :
    ¬(gap ≤ e.1 ∧ e.1 < gap+size) ∧ ¬(gap ≤ e.2 ∧ e.2 < gap+size) := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp he
  exact ⟨raiseRank_outside _ _ _,raiseRank_outside _ _ _⟩

theorem placeInner_bounds {inside : Order} {size : ℕ} (h : Bounded size inside)
    (gap : ℕ) (flip : Bool) :
    ∀ e ∈ placeInner inside size gap flip,
      e.1 < e.2 ∧ gap ≤ e.1 ∧ e.2 < gap+size := by
  intro e he
  cases flip <;> simp only [placeInner, Bool.false_eq_true, ↓reduceIte, List.mem_map] at he
  · obtain ⟨a,ha,rfl⟩ := he
    have := h a ha
    dsimp only
    omega
  · obtain ⟨a,ha,rfl⟩ := he
    have := h a ha
    dsimp only
    omega

theorem placeInner_nodup {inside : Order} {size : ℕ} (hb : Bounded size inside)
    (hn : inside.Nodup) (gap : ℕ) (flip : Bool) :
    (placeInner inside size gap flip).Nodup := by
  cases flip <;> simp only [placeInner, Bool.false_eq_true, ↓reduceIte]
  · apply hn.map
    intro a b hab
    apply Prod.ext
    · have := congrArg Prod.fst hab
      dsimp only at this
      omega
    · have := congrArg Prod.snd hab
      dsimp only at this
      omega
  · apply List.Nodup.map_on _ hn
    intro a ha b hb' hab
    have ha' := hb a ha
    have hb' := hb b hb'
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    dsimp only at h1 h2
    apply Prod.ext <;> omega

theorem normalize_bounded {es : Order} {n : ℕ} (hb : Bounded n es)
    (hlen : es.length+1=n) : Bounded n (normalize es) := by
  have hdir : Bounded n (sortEdges (es.map orientEdge)) := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ((sortEdges_mem _ _).mp he)
    have ha' := hb a ha
    simpa [orientEdge, min_eq_left (Nat.le_of_lt ha'.1), max_eq_right (Nat.le_of_lt ha'.1)] using ha'
  unfold normalize
  dsimp only
  split
  · exact hdir
  · intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ((sortEdges_mem _ _).mp he)
    have := hdir a ha
    dsimp only
    omega

theorem normalize_nodup {es : Order} {n : ℕ} (hb : Bounded n es)
    (hlen : es.length+1=n) (hn : es.Nodup) : (normalize es).Nodup := by
  have hmap : es.map orientEdge = es := by
    conv_rhs => rw [← List.map_id es]
    apply List.map_congr_left
    intro e he
    have := (hb e he).1.le
    simp [orientEdge, min_eq_left this, max_eq_right this]
  have hdir : (sortEdges (es.map orientEdge)).Nodup := by
    rw [hmap]
    exact (sortEdges_perm es).nodup_iff.mpr hn
  unfold normalize
  dsimp only
  split
  · exact hdir
  · apply (sortEdges_perm _).nodup_iff.mpr
    apply List.Nodup.map_on _ hdir
    intro a ha b hb' hab
    rw [hmap] at ha hb'
    have ha' := hb a ((sortEdges_mem _ _).mp ha)
    have hb' := hb b ((sortEdges_mem _ _).mp hb')
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    dsimp only at h1 h2
    apply Prod.ext <;> omega

theorem normalize_sorted (es : Order) : (normalize es).Pairwise (· ≤ ·) := by
  unfold normalize
  dsimp only
  split <;> apply sortEdges_pairwise

/-- The raw concatenation really uses distinct edges on disjoint vertex blocks. -/
theorem join_raw_invariants {n size : ℕ} {outer inside : Order} {cut : Cut}
    (hsize : 0<size) (hlt : size<n)
    (hol : outer.length+1=n-size) (hil : inside.length+1=size)
    (hob : Bounded (n-size) outer) (hib : Bounded size inside)
    (hon : outer.Nodup) (hin : inside.Nodup) (hc : cut ∈ cuts outer size)
    (flip : Bool) :
    let raw := raised outer size cut.gap ++ [cut.bridge] ++ placeInner inside size cut.gap flip
    Bounded n raw ∧ raw.Nodup := by
  obtain ⟨hgap,j,q,hj,hq,hqout,hbridge⟩ := cuts_bounds hc
  have hinside : cut.gap ≤ cut.gap+j ∧ cut.gap+j < cut.gap+size := by omega
  have hbridgeBounds : cut.bridge.1 < cut.bridge.2 ∧ cut.bridge.2<n := by
    rw [hbridge]
    dsimp [orientEdge]
    omega
  have hbridgeCross :
      (cut.gap ≤ cut.bridge.1 ∧ cut.bridge.1<cut.gap+size) ∨
      (cut.gap ≤ cut.bridge.2 ∧ cut.bridge.2<cut.gap+size) := by
    rw [hbridge]
    dsimp [orientEdge]
    omega
  have hbridgeOutside :
      ¬(cut.gap ≤ cut.bridge.1 ∧ cut.bridge.1<cut.gap+size) ∨
      ¬(cut.gap ≤ cut.bridge.2 ∧ cut.bridge.2<cut.gap+size) := by
    rw [hbridge]
    dsimp [orientEdge]
    omega
  have hout : Bounded n (raised outer size cut.gap) := by
    have := raised_bounded hob size cut.gap
    convert this using 1 <;> omega
  have hin' := placeInner_bounds hib cut.gap flip
  have hrb : cut.bridge ∉ raised outer size cut.gap := by
    intro h
    have := raised_outside h
    tauto
  have hbi : cut.bridge ∉ placeInner inside size cut.gap flip := by
    intro h
    have := hin' _ h
    omega
  have hdis : List.Disjoint (raised outer size cut.gap) (placeInner inside size cut.gap flip) := by
    intro e he hi
    have := raised_outside he
    have := hin' e hi
    omega
  constructor
  · intro e he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with (he | rfl) | he
    · exact hout e he
    · exact hbridgeBounds
    · have := hin' e he
      exact ⟨this.1,by omega⟩
  · apply List.Nodup.append
    · exact (raised_nodup hon size cut.gap).append (by simp) (by simpa using hrb)
    · exact placeInner_nodup hib hin cut.gap flip
    · intro e he hi
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hdis he hi
      · exact hbi hi

/-- Exact endpoint bounds, no loops and no repeated edges for every counted state. -/
theorem Reachable.invariants {n : ℕ} {es : Order} (h : Reachable n es) :
    Bounded n es ∧ es.Nodup ∧ es.Pairwise (· ≤ ·) := by
  induction h with
  | singleton => simp [Bounded]
  | @join n size outer inside cut hs hn hout hin hc flip iho ihi =>
    have hol := hout.length.2
    have hil := hin.length.2
    have hi := join_raw_invariants hs hn hol hil iho.1 ihi.1 iho.2.1 ihi.2.1 hc flip
    have hl : (raised outer size cut.gap ++ [cut.bridge] ++
        placeInner inside size cut.gap flip).length+1=n := by
      cases flip <;> simp [raised,placeInner] <;> omega
    exact ⟨normalize_bounded hi.1 hl,normalize_nodup hi.1 hl hi.2,normalize_sorted _⟩

theorem Reachable.bounded {n : ℕ} {es : Order} (h : Reachable n es) : Bounded n es := h.invariants.1

theorem Reachable.nodup {n : ℕ} {es : Order} (h : Reachable n es) : es.Nodup := h.invariants.2.1

theorem Reachable.sorted {n : ℕ} {es : Order} (h : Reachable n es) :
    es.Pairwise (· ≤ ·) := h.invariants.2.2

end ExactPath.IntervalExperiment
