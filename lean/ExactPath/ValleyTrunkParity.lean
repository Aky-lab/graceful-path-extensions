import ExactPath.ValleyTrunkSource

namespace ExactPath.ValleyPattern
universe u

/-- A singleton source-edge interval has exactly that edge's physical length. -/
theorem intervalLength_single {n : ℕ} (length : Fin n → ℕ) (i : Fin n) :
    intervalLength length i.val (i.val+1)=length i := by
  unfold intervalLength
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hv : j.val ≠ i.val := fun h => hji (Fin.ext h)
    have hh : ¬(i.val ≤ j.val ∧ j.val < i.val+1) := by omega
    simp only [if_neg hh]
  · simp

/-- Any interval ending before the final spine edge contains only even edges. -/
theorem intervalLength_even_before_last {n : ℕ} (length : Fin n → ℕ)
    (he : ∀ e, e.val+1<n → length e%2=0) {a b : ℕ} (hb : b<n) :
    intervalLength length a b%2=0 := by
  unfold intervalLength
  rw [Finset.sum_nat_mod]
  have hz : (∑ e : Fin n, (if a≤e.val ∧ e.val<b then length e else 0)%2)=0 := by
    apply Finset.sum_eq_zero
    intro e _
    split_ifs with h
    · exact he e (by omega)
    · rfl
  rw [hz]

/-- Precisely the final central source edge is odd; hence the total physical
spine length is odd. -/
theorem intervalLength_total_odd {n : ℕ} (hn : 0<n) (length : Fin n → ℕ)
    (he : ∀ e, e.val+1<n → length e%2=0)
    (ho : length ⟨n-1,by omega⟩%2=1) : intervalLength length 0 n%2=1 := by
  have hs := intervalLength_add length (Nat.zero_le (n-1)) (show n-1≤n by omega)
  have hev := intervalLength_even_before_last length he (a := 0) (b := n-1) (by omega)
  have hsingle := intervalLength_single length (⟨n-1,by omega⟩ : Fin n)
  have hn1 : n-1+1=n := by omega
  simp only [hn1] at hsingle
  rw [hsingle] at hs
  rw [← hs,Nat.add_mod,hev,ho]

theorem lastArmSite_even {A : Type u} (site : A → ℕ) (previous : ℕ) (arms : List A)
    (hp : previous%2=0) (he : ∀ a ∈ arms, site a%2=0) :
    lastArmSite site previous arms%2=0 := by
  induction arms generalizing previous with
  | nil => exact hp
  | cons a as ih => exact ih (site a) (he a (by simp)) (fun b hb => he b (List.mem_cons_of_mem a hb))

theorem orderedTrunkSteps_even {A : Type u} (site side : A → ℕ)
    (previous : ℕ) (arms : List A)
    (hprev : ∀ a ∈ arms, previous < site a)
    (horder : arms.Pairwise (fun a b => site a < site b))
    (hside : ∀ a ∈ arms, 0 < side a)
    (hp : previous%2=0) (he : ∀ a ∈ arms, site a%2=0 ∧ side a%2=0) :
    ∀ s ∈ orderedTrunkSteps site side previous arms hprev horder hside,
      s.trunkLength%2=0 ∧ s.sideLength%2=0 := by
  induction arms generalizing previous with
  | nil => simp [orderedTrunkSteps]
  | cons a as ih =>
    intro s hs
    simp only [orderedTrunkSteps,List.mem_cons] at hs
    rcases hs with rfl | hs
    · have ha := he a (by simp)
      dsimp
      exact ⟨by omega,ha.2⟩
    · exact ih _ _ _ _ (he a (by simp)).1
        (fun b hb => he b (List.mem_cons_of_mem a hb)) s hs

/-- All computed internal links and physical arms are even, the left exterior
is even, and the right exterior alone is odd. -/
theorem orderedTrunkLengths_parity {A : Type u}
    (total : ℕ) (site side : A → ℕ) (a : A) (arms : List A)
    (hcomplete : ∀ b, b=a ∨ b∈arms)
    (horder : (a::arms).Pairwise (fun b c => site b < site c))
    (hinterior : ∀ b, 0 < site b ∧ site b < total)
    (hside : ∀ b, 0 < side b)
    (ht : total%2=1) (he : ∀ b, site b%2=0 ∧ side b%2=0) :
    let D := orderedTrunkLengths total site side a arms hcomplete horder hinterior hside
    D.left%2=0 ∧ D.firstSide%2=0 ∧ D.right%2=1 ∧
      ∀ s∈D.steps, s.trunkLength%2=0 ∧ s.sideLength%2=0 := by
  have hl := lastArmSite_even site (site a) arms (he a).1 (fun b _ => (he b).1)
  have hlt := lastArmSite_lt site arms (hinterior a).2 (fun b _ => (hinterior b).2)
  refine ⟨(he a).1,(he a).2,?_,?_⟩
  · change (total-lastArmSite site (site a) arms)%2=1
    omega
  · exact orderedTrunkSteps_even site side (site a) arms _ _ _ (he a).1 (fun b _ => he b)

end ExactPath.ValleyPattern
