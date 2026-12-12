import ExactPath.TipGapLiteralExtension

/-! Elementary geometric counting ingredients for the separation bound.
These lemmas do not assume an insertion count or a site-counting oracle. -/
namespace ExactPath.TipGap.Finite
open RegularGap
set_option maxHeartbeats 0

/-- The lower final hole has at most 2s-1 possible positions, forced by the
old edge of length s avoiding a collision with the newly inserted tip edge. -/
theorem lower_slot_bounds (a s x : ℕ) (hs : 1≤s)
    (hchanged : Nat.dist (openTwo x (x+s) a) (openTwo x (x+s) (a+s)) ≠ s) :
    a+2≤x+s ∧ x≤a+s := by
  simp only [openTwo,min_eq_left (by omega : x≤x+s),max_eq_right (by omega : x≤x+s),
    openRank,Nat.dist] at hchanged
  split_ifs at hchanged <;> omega

def slotInterval (a s : ℕ) : Finset ℕ := Finset.Icc (a+2-s) (a+s)

theorem lower_slot_mem_interval (a s x : ℕ) (hs : 1≤s)
    (hchanged : Nat.dist (openTwo x (x+s) a) (openTwo x (x+s) (a+s)) ≠ s) :
    x∈slotInterval a s := by
  obtain ⟨hl,hu⟩ := lower_slot_bounds a s x hs hchanged
  simp only [slotInterval,Finset.mem_Icc]
  constructor <;> omega

theorem slotInterval_card_le (a s : ℕ) (hs : 1≤s) :
    (slotInterval a s).card≤2*s-1 := by
  simp only [slotInterval,Nat.card_Icc]
  omega

theorem dist_eq_two_positions (v x d : ℕ) (h : Nat.dist v x=d) :
    v=x+d ∨ v=x-d := by
  unfold Nat.dist at h
  omega

/-- A fixed endpoint and bridge length allow at most two old parent ranks. -/
theorem distance_fiber_card_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (f : V → ℕ) (hf : Function.Injective f) (x d : ℕ) :
    (Finset.univ.filter (fun v => Nat.dist (f v) x=d)).card≤2 := by
  let A := Finset.univ.filter (fun v => Nat.dist (f v) x=d)
  have hi : (A.image f).card=A.card := Finset.card_image_of_injective A hf
  have hsub : A.image f ⊆ {x+d,x-d} := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    have hh := (Finset.mem_filter.mp hw).2
    simpa only [Finset.mem_insert,Finset.mem_singleton] using dist_eq_two_positions (f w) x d hh
  have hcard := Finset.card_le_card hsub
  have htwo : ({x+d,x-d} : Finset ℕ).card≤2 := by
    calc
      _ ≤ ({x-d} : Finset ℕ).card+1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  exact (hi ▸ hcard).trans htwo

/-- Either orientation of the two new vertices allows at most four parent ranks. -/
theorem either_distance_fiber_card_le_four {V : Type*} [Fintype V] [DecidableEq V]
    (f : V → ℕ) (hf : Function.Injective f) (x y d : ℕ) :
    (Finset.univ.filter (fun v => Nat.dist (f v) x=d ∨ Nat.dist (f v) y=d)).card≤4 := by
  have heq : (Finset.univ.filter (fun v => Nat.dist (f v) x=d ∨ Nat.dist (f v) y=d)) =
      (Finset.univ.filter (fun v => Nat.dist (f v) x=d)) ∪
      (Finset.univ.filter (fun v => Nat.dist (f v) y=d)) := by
    ext v
    simp
  rw [heq]
  calc
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 2+2 := Nat.add_le_add (distance_fiber_card_le_two f hf x d)
      (distance_fiber_card_le_two f hf y d)
    _ = 4 := by decide

theorem four_odd_sum (K : ℕ) : (∑ s ∈ Finset.Icc 1 K, 4*(2*s-1))=4*K^2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1≤K+1),ih]
    have hh : 2*(K+1)-1=2*K+1 := by omega
    rw [hh]
    ring

end ExactPath.TipGap.Finite
