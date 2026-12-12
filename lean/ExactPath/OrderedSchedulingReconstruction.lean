import ExactPath.OrderedSchedulingTree

/-! # Reconstructing actual rooted side/order data from side schedules -/
namespace ExactPath.OrderedPattern.Scheduling
open DeadlineScheduling
open scoped BigOperators
attribute [local instance] Classical.propDecidable

noncomputable def orderIndex {α : Type} [Fintype α]
    (o : LinearOrder α) : α ≃ Fin (Fintype.card α) := by
  letI : LinearOrder α := o
  exact (Fintype.orderIsoFinOfCardEq α rfl).symm.toEquiv

 theorem orderIndex_lt {α : Type} [Fintype α]
    (o : LinearOrder α) (x y : α) : orderIndex o x < orderIndex o y ↔ o.lt x y := by
  letI : LinearOrder α := o
  exact (Fintype.orderIsoFinOfCardEq α rfl).symm.lt_iff_lt

noncomputable def scheduleIndex {α : Type} [Fintype α] [PartialOrder α]
    (s : Schedule α) : α ≃ Fin (Fintype.card α) := orderIndex s.order

 theorem scheduleIndex_lt {α : Type} [Fintype α] [PartialOrder α]
    (s : Schedule α) (x y : α) : scheduleIndex s x < scheduleIndex s y ↔ s.order.lt x y :=
  orderIndex_lt s.order x y

variable {V : Type} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
  {r : V} (E : RootedEdgeEncoding G r) (side : G.edgeSet → Bool)

abbrev SideSchedules := ∀ b : Bool, @Schedule (Job G side b) (jobOrder E side b)

noncomputable def sideIndex (ss : SideSchedules E side) (b : Bool) (j : Job G side b) : ℕ :=
  @scheduleIndex _ _ (jobOrder E side b) (ss b) j |>.val

 theorem sideIndex_injective (ss : SideSchedules E side) (b : Bool) :
    Function.Injective (sideIndex E side ss b) := by
  intro x y h
  exact (@scheduleIndex _ _ (jobOrder E side b) (ss b)).injective (Fin.ext h)

noncomputable def mergedRank (ss : SideSchedules E side) (e : G.edgeSet) : ℕ :=
  if h : side e = false then 2 * sideIndex E side ss false ⟨e,h⟩
  else 2 * sideIndex E side ss true ⟨e, Bool.eq_true_of_not_eq_false h⟩ + 1

 theorem mergedRank_job (ss : SideSchedules E side) (b : Bool) (j : Job G side b) :
    mergedRank E side ss j.edge = 2 * sideIndex E side ss b j + if b then 1 else 0 := by
  cases b <;> simp [mergedRank, j.onSide]

 theorem mergedRank_injective (ss : SideSchedules E side) :
    Function.Injective (mergedRank E side ss) := by
  intro e f h
  let x : Job G side (side e) := ⟨e,rfl⟩
  let y : Job G side (side f) := ⟨f,rfl⟩
  have hx := mergedRank_job E side ss (side e) x
  have hy := mergedRank_job E side ss (side f) y
  change mergedRank E side ss e = _ at hx
  change mergedRank E side ss f = _ at hy
  have heq : side e = side f := by
    cases he : side e <;> cases hf : side f <;> simp_all <;> omega
  let y' : Job G side (side e) := ⟨f, heq.symm⟩
  have hy' := mergedRank_job E side ss (side e) y'
  change mergedRank E side ss f = _ at hy'
  have hi : sideIndex E side ss (side e) x = sideIndex E side ss (side e) y' := by omega
  exact congrArg Job.edge (sideIndex_injective E side ss (side e) hi)

noncomputable def ofSchedules (hs : RootSides G r side) (ss : SideSchedules E side) : Data G where
  root := r
  side := side
  sides := hs
  rank := mergedRank E side ss
  rank_injective := mergedRank_injective E side ss
  ancestor_before e f h := by
    have heq := side_strictAncestor E side hs e f h
    let x : Job G side (side e) := ⟨e,rfl⟩
    let y : Job G side (side e) := ⟨f,heq.symm⟩
    letI := jobOrder E side (side e)
    have hle : x ≤ y := (ancestry_iff E e f).mpr (Or.inr h)
    have hne : x ≠ y := by
      intro hh
      exact h.1 (congrArg (fun j => j.edge.val) hh)
    have hlt := DeadlineScheduling.strict_precedence (ss (side e)) (lt_of_le_of_ne hle hne)
    have hi := (scheduleIndex_lt (ss (side e)) x y).mpr hlt
    have hx := mergedRank_job E side ss (side e) x
    have hy := mergedRank_job E side ss (side e) y
    change mergedRank E side ss e = _ at hx
    change mergedRank E side ss f = _ at hy
    change sideIndex E side ss (side e) x < sideIndex E side ss (side e) y at hi
    omega

 theorem ofSchedules_earlier_iff (hs : RootSides G r side) (ss : SideSchedules E side)
    (b : Bool) (x y : Job G side b) :
    letI := jobOrder E side b;
    y.edge ∈ (ofSchedules E side hs ss).earlier x.edge ↔
      (ss b).order.le y x ∧ ¬ y ≤ x := by
  classical
  letI := jobOrder E side b
  simp only [Data.earlier, Finset.mem_filter, Finset.mem_univ, true_and]
  change (side y.edge = side x.edge ∧ mergedRank E side ss y.edge < mergedRank E side ss x.edge ∧
    ¬ StrictAncestor G r y.edge.val x.edge.val) ↔ _
  have hside : side y.edge = side x.edge := y.onSide.trans x.onSide.symm
  rw [mergedRank_job E side ss b y, mergedRank_job E side ss b x]
  have hr : 2 * sideIndex E side ss b y + (if b then 1 else 0) <
      2 * sideIndex E side ss b x + (if b then 1 else 0) ↔
      (ss b).order.lt y x := by
    rw [← scheduleIndex_lt]
    change _ ↔ sideIndex E side ss b y < sideIndex E side ss b x
    omega
  rw [hr]
  change (_ ∧ _ ∧ _) ↔ _ ∧ ¬ E.Ancestor (child E y.edge).val (child E x.edge).val
  rw [ancestry_iff, (ss b).order.lt_iff_le_not_ge]
  constructor
  · rintro ⟨_,⟨hle,hnot⟩,hn⟩
    refine ⟨hle, ?_⟩
    rintro (he | ha)
    · exact hnot (by have hh := Job.ext y x he; rw [hh]; exact (ss b).order.le_refl x)
    · exact hn ha
  · rintro ⟨hle, hn⟩
    refine ⟨hside, ⟨hle, ?_⟩, fun ha => hn (Or.inr ha)⟩
    intro hge
    exact hn (Or.inl (congrArg Job.edge ((ss b).order.le_antisymm y x hle hge)))

noncomputable def scheduleEarlier (ss : SideSchedules E side) (b : Bool)
    (x : Job G side b) : Finset (Job G side b) := by
  classical
  letI := jobOrder E side b
  exact Finset.univ.filter (fun j => (ss b).order.le j x ∧ ¬ j ≤ x)

 theorem ofSchedules_sum (hs : RootSides G r side) (ss : SideSchedules E side)
    {M : Type} [AddCommMonoid M] (p : G.edgeSet → M) (b : Bool) (x : Job G side b) :
    letI := jobOrder E side b;
    (∑ j ∈ scheduleEarlier E side ss b x, p j.edge) =
      ∑ e ∈ (ofSchedules E side hs ss).earlier x.edge, p e := by
  classical
  letI := jobOrder E side b
  apply Finset.sum_bij (fun j _ => j.edge)
  · intro j hj
    exact (ofSchedules_earlier_iff E side hs ss b x j).mpr (by simpa [scheduleEarlier] using hj)
  · intro j hj k hk h
    exact Job.ext _ _ h
  · intro e he
    have hside : side e = b := (Finset.mem_filter.mp he).2.1.trans x.onSide
    let j : Job G side b := ⟨e,hside⟩
    exact ⟨j, by simpa [scheduleEarlier] using
      (ofSchedules_earlier_iff E side hs ss b x j).mp he, rfl⟩
  · intros; rfl

/-- Target-only real tests, one for each rooted side. They contain no edge order. -/
def MarginTest (p : G.edgeSet → ℝ) (eta : ℝ) : Prop :=
  ∀ b : Bool, letI := jobOrder E side b;
    DeadlineTest (fun j : Job G side b => p j.edge)
      (fun j => ancestorWork (fun k : Job G side b => p k.edge) j +
        (1 + 1 / (1 + eta)) * p j.edge)

/-- Exact soundness and completeness against actual Data: the root and side
assignment are fixed but a natural rank order is sought, not supplied. -/
theorem exists_data_margin_iff_test (hs : RootSides G r side)
    (p : G.edgeSet → ℝ) (hp : ∀ e, 0 < p e) (eta : ℝ) (heta : 0 < 1 + eta) :
    (∃ D : Data G, D.root = r ∧ D.side = side ∧ D.RelativeMargin eta p) ↔
      MarginTest E side p eta := by
  constructor
  · rintro ⟨D, hr, hside, hm⟩
    subst r
    subst side
    intro b
    exact D.relativeMargin_deadlineTest E p (fun e => (hp e).le) eta heta hm b
  · intro ht
    let ss : SideSchedules E side := fun b =>
      @earliestDeadline _ _ (jobOrder E side b)
        (fun j => @ancestorWork _ _ (jobOrder E side b)
          (fun k : Job G side b => p k.edge) j + (1 + 1 / (1 + eta)) * p j.edge)
    refine ⟨ofSchedules E side hs ss, rfl, rfl, ?_⟩
    intro e
    let b := side e
    let x : Job G side b := ⟨e,rfl⟩
    letI := jobOrder E side b
    have hf : Feasible (ss b) (fun j => p j.edge)
        (fun j => ancestorWork (fun k : Job G side b => p k.edge) j +
          (1 + 1 / (1 + eta)) * p j.edge) :=
      test_sufficient _ _ (fun j => (hp j.edge).le) (ht b)
    have hi := (relative_margin_iff (ss b) (fun j => p j.edge) eta heta x).mp (hf x)
    change (1 + eta) * (∑ j ∈ scheduleEarlier E side ss b x, p j.edge) ≤ p x.edge at hi
    rw [ofSchedules_sum E side hs ss p b x] at hi
    exact hi

/-- Strict actual earlier-nonancestor width inequalities. -/
def PacketMargin (D : Data G) (a : G.edgeSet → ℕ) : Prop :=
  ∀ e, (∑ f ∈ D.earlier e, a f) < a e

def PacketTest (a : G.edgeSet → ℕ) : Prop :=
  ∀ b : Bool, letI := jobOrder E side b;
    DeadlineTest (fun j : Job G side b => (a j.edge : ℝ))
      (fun j => ancestorWork (fun k : Job G side b => (a k.edge : ℝ)) j +
        2 * (a j.edge : ℝ) - 1)

/-- The exact strict integer-width test against existence of an actual order. -/
theorem exists_data_packet_iff_test (hs : RootSides G r side)
    (a : G.edgeSet → ℕ) (ha : ∀ e, 0 < a e) :
    (∃ D : Data G, D.root = r ∧ D.side = side ∧ PacketMargin D a) ↔
      PacketTest E side a := by
  constructor
  · rintro ⟨D, hr, hside, hm⟩
    subst r
    subst side
    intro b
    letI := jobOrder E D.side b
    apply test_necessary (D.schedule E b) _ _
      (fun j => by positivity)
    intro x
    rw [completion_decomposition, D.interference_eq E b (fun e => (a e : ℝ)) x]
    have hh : (∑ e ∈ D.earlier x.edge, (a e : ℝ)) + 1 ≤ (a x.edge : ℝ) := by
      exact_mod_cast Nat.add_one_le_iff.mpr (hm x.edge)
    linarith
  · intro ht
    let ss : SideSchedules E side := fun b =>
      @earliestDeadline _ _ (jobOrder E side b)
        (fun j => @ancestorWork _ _ (jobOrder E side b)
          (fun k : Job G side b => (a k.edge : ℝ)) j + 2 * (a j.edge : ℝ) - 1)
    refine ⟨ofSchedules E side hs ss, rfl, rfl, ?_⟩
    intro e
    let b := side e
    let x : Job G side b := ⟨e,rfl⟩
    letI := jobOrder E side b
    have hf : Feasible (ss b) (fun j => (a j.edge : ℝ))
        (fun j => ancestorWork (fun k : Job G side b => (a k.edge : ℝ)) j +
          2 * (a j.edge : ℝ) - 1) :=
      test_sufficient _ _ (fun j => by positivity) (ht b)
    have hi := hf x
    rw [completion_decomposition] at hi
    have heq : interference (ss b) (fun j => (a j.edge : ℝ)) x =
        ∑ e ∈ (ofSchedules E side hs ss).earlier x.edge, (a e : ℝ) := by
      simpa only [interference, scheduleEarlier] using
        ofSchedules_sum E side hs ss (fun e => (a e : ℝ)) b x
    rw [heq] at hi
    have hh : (∑ e ∈ (ofSchedules E side hs ss).earlier x.edge, (a e : ℝ)) <
        (a x.edge : ℝ) := by linarith
    exact_mod_cast hh

end ExactPath.OrderedPattern.Scheduling
