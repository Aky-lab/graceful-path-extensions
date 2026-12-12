import ExactPath.TipGapSeparationInventory

namespace ExactPath.TipGap.Finite
open RegularGap
open scoped Classical
noncomputable section
set_option maxHeartbeats 0
universe u

/-- The smaller endpoint rank of a literal old edge. -/
def edgeLow {V : Type u} (f : V → ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun v w => min (f v) (f w),fun _ _ => min_comm _ _⟩

theorem edgeLength_from_low {V : Type u} (f : V → ℕ) (φ : ℕ → ℕ) (e : Sym2 V) :
    edgeLength (φ ∘ f) e =
      Nat.dist (φ (edgeLow f e)) (φ (edgeLow f e+edgeLength f e)) := by
  induction e using Sym2.inductionOn with
  | _ v w =>
    change Nat.dist (φ (f v)) (φ (f w)) =
      Nat.dist (φ (min (f v) (f w))) (φ (min (f v) (f w)+Nat.dist (f v) (f w)))
    rcases le_total (f v) (f w) with h | h
    · rw [min_eq_left h,Nat.dist_eq_sub_of_le h,Nat.add_sub_of_le h]
    · rw [min_eq_right h,Nat.dist_eq_sub_of_le_right h,Nat.add_sub_of_le h,Nat.dist_comm]

def edgeLowAt {V : Type u} {G : SimpleGraph V} {n : ℕ}
    (f : GracefulLabeling G n) (s : ℕ) : ℕ :=
  if h : 1≤s ∧ s≤n then
    edgeLow (fun v => (f.label v).val) (outerEdgeAt f s h.1 h.2).val else 0

/-- The gap interval is derived from the actual old edge of the tip length. -/
theorem joint_lower_slot_interval {V : Type u} {G : SimpleGraph V} {n : ℕ}
    (f : GracefulLabeling G n) (r : V) (x y : Fin (n+3)) (h : JointAt f r x y)
    (hs : 1≤Nat.dist x.val y.val) (hsn : Nat.dist x.val y.val≤n) :
    min x.val y.val∈slotInterval (edgeLowAt f (Nat.dist x.val y.val)) (Nat.dist x.val y.val) := by
  let s := Nat.dist x.val y.val
  let e := outerEdgeAt f s hs hsn
  have he : edgeLength (fun v => (f.label v).val) e.val=s := by
    rw [f.edge_length,outerEdgeAt_color]
  have hno := joint_old_tip_collision f r x y h e
  have hlen := edgeLength_from_low (fun v => (f.label v).val) (openTwo x y) e.val
  rw [he] at hlen
  change edgeLength (fun v => openTwo x y (f.label v)) e.val = _ at hlen
  rw [hlen] at hno
  have ha : edgeLowAt f s=edgeLow (fun v => (f.label v).val) e.val := by
    have hb : 1≤s ∧ s≤n := ⟨hs,hsn⟩
    simp only [edgeLowAt,dif_pos hb,e]
  have hmax : max x.val y.val=min x.val y.val+s := by
    dsimp [s]
    rw [Nat.dist_eq_max_sub_min]
    omega
  have hopen : openTwo x y=openTwo (min x.val y.val) (min x.val y.val+s) := by
    funext v
    simp only [openTwo,hmax,min_eq_left (by omega : min x.val y.val≤min x.val y.val+s),
      max_eq_right (by omega : min x.val y.val≤min x.val y.val+s)]
  rw [hopen] at hno
  rw [ha]
  exact lower_slot_mem_interval _ _ _ hs hno

def gapBridgeLength {V : Type u} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (f : GracefulLabeling G n) (x y : Fin (n+3)) : ℕ :=
  (∑ i : Fin (n+2), (i.val+1))-graphLengthSum G (fun v => openTwo x y (f.label v))-
    Nat.dist x.val y.val

theorem joint_bridge_length {V : Type u} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (f : GracefulLabeling G n) (r : V) (x y : Fin (n+3)) (h : JointAt f r x y) :
    Nat.dist (openTwo x y (f.label r)) x=gapBridgeLength f x y := by
  have hh := joint_length_sum f r x y h
  unfold gapBridgeLength
  omega

theorem gapBridgeLength_comm {V : Type u} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (f : GracefulLabeling G n) (x y : Fin (n+3)) : gapBridgeLength f x y=gapBridgeLength f y x := by
  simp only [gapBridgeLength,openTwo_comm x.val y.val,Nat.dist_comm x.val y.val]

/-- The four-parent bound uses both orientations and the same uniquely missing
bridge length, not an independently assumed bound on candidate sites. -/
theorem fixed_slots_card_le_four {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} (f : GracefulLabeling G n) (x y : Fin (n+3)) :
    (Finset.univ.filter (fun r => JointAt f r x y ∨ JointAt f r y x)).card≤4 := by
  let φ : V → ℕ := fun v => openTwo x y (f.label v)
  have hi : Function.Injective φ := (openTwo_injective x y).comp f.label_injective
  apply (Finset.card_le_card (t := Finset.univ.filter (fun r =>
    Nat.dist (φ r) x=gapBridgeLength f x y ∨ Nat.dist (φ r) y=gapBridgeLength f x y)) ?_).trans
      (either_distance_fiber_card_le_four φ hi x y (gapBridgeLength f x y))
  intro r hr
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rcases (Finset.mem_filter.mp hr).2 with h | h
  · exact Or.inl (joint_bridge_length f r x y h)
  · right
    have hh := joint_bridge_length f r y x h
    simpa only [φ,openTwo_comm y.val x.val,gapBridgeLength_comm f y x] using hh

/-- Sites for an unordered pair of final slots x and x+s. -/
def slotSites {V : Type u} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (f : GracefulLabeling G n) (s x : ℕ) : Finset V :=
  Finset.univ.filter fun r => ∃ a b : Fin (n+3), a.val=x ∧ b.val=x+s ∧
    (JointAt f r a b ∨ JointAt f r b a)

theorem slotSites_card_le_four {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} (f : GracefulLabeling G n) (s x : ℕ) :
    (slotSites f s x).card≤4 := by
  by_cases h : (slotSites f s x).Nonempty
  · obtain ⟨r,hr⟩ := h
    obtain ⟨a,b,ha,hb,_⟩ := (Finset.mem_filter.mp hr).2
    apply (Finset.card_le_card (t := Finset.univ.filter (fun r => JointAt f r a b ∨ JointAt f r b a)) ?_).trans
      (fixed_slots_card_le_four f a b)
    intro q hq
    obtain ⟨a',b',ha',hb',hq⟩ := (Finset.mem_filter.mp hq).2
    have he1 : a'=a := Fin.ext (ha'.trans ha.symm)
    have he2 : b'=b := Fin.ext (hb'.trans hb.symm)
    subst a'; subst b'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp

def jointSitesWithin {V : Type u} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (f : GracefulLabeling G n) (K : ℕ) : Finset V :=
  Finset.univ.filter fun r => ∃ x y : Fin (n+3),
    1≤Nat.dist x.val y.val ∧ Nat.dist x.val y.val≤K ∧ JointAt f r x y

/-- For any fixed actual graceful predecessor order, at most 4K² prescribed
vertices permit a joint two-edge arm whose new vertices are at separation at
most K≤n. Here n is the old edge count, so the old vertex count is n+1.
Both new-vertex orientations and all simultaneous insertions are included. -/
theorem separation_site_bound {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} (f : GracefulLabeling G n) (K : ℕ) (hK : K≤n) :
    (jointSitesWithin f K).card≤4*K^2 := by
  let U := (Finset.Icc 1 K).biUnion fun s =>
    (slotInterval (edgeLowAt f s) s).biUnion (slotSites f s)
  have hsub : jointSitesWithin f K ⊆ U := by
    intro r hr
    obtain ⟨x,y,hs,hb,hj⟩ := (Finset.mem_filter.mp hr).2
    let s := Nat.dist x.val y.val
    let a := min x.val y.val
    apply Finset.mem_biUnion.mpr
    refine ⟨s,Finset.mem_Icc.mpr ⟨hs,hb⟩,Finset.mem_biUnion.mpr ⟨a,?_,?_⟩⟩
    · exact joint_lower_slot_interval f r x y hj hs (hb.trans hK)
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rcases le_total x.val y.val with h | h
      · refine ⟨x,y,by simp [a,min_eq_left h],?_,Or.inl hj⟩
        dsimp [a,s]
        rw [min_eq_left h,Nat.dist_eq_sub_of_le h,Nat.add_sub_of_le h]
      · refine ⟨y,x,by simp [a,min_eq_right h],?_,Or.inr hj⟩
        dsimp [a,s]
        rw [min_eq_right h,Nat.dist_eq_sub_of_le_right h,Nat.add_sub_of_le h]
  calc
    (jointSitesWithin f K).card ≤ U.card := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ Finset.Icc 1 K, ((slotInterval (edgeLowAt f s) s).biUnion (slotSites f s)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ s ∈ Finset.Icc 1 K, 4*(2*s-1) := by
      apply Finset.sum_le_sum
      intro s hs
      calc
        _ ≤ ∑ x ∈ slotInterval (edgeLowAt f s) s, (slotSites f s x).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ slotInterval (edgeLowAt f s) s, 4 :=
          Finset.sum_le_sum (fun x _ => slotSites_card_le_four f s x)
        _ = 4*(slotInterval (edgeLowAt f s) s).card := by simp [Nat.mul_comm]
        _ ≤ 4*(2*s-1) := Nat.mul_le_mul_left 4 (slotInterval_card_le _ _ (Finset.mem_Icc.mp hs).1)
    _ = 4*K^2 := four_odd_sum K

end
end ExactPath.TipGap.Finite
