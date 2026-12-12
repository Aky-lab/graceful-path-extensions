import ExactPath.MultiscaleAllocationCorrected
import ExactPath.MultiscaleAllocationLargeCounts

/-! # Common-tail allocation with actual, injectively marked seed orders -/
namespace ExactPath.FourLeafPattern
attribute [local instance] Classical.propDecidable
open Filter Asymptotics MultiscaleAllocation
open scoped BigOperators

variable {I : Type} {m q : ℕ}

/-- Extend the actual seed orders to all depth coordinates. Unmarked ordinary
pieces do not constrain the parity allocation. -/
noncomputable def markedOrder (mark : I → Fin q) (order : ℕ → I → ℕ)
    (t : ℕ) (j : Fin q) : ℕ :=
  if h : ∃ i,mark i=j then order t h.choose else 0

theorem markedOrder_apply (mark : I → Fin q) (hinj : Function.Injective mark)
    (order : ℕ → I → ℕ) (t : ℕ) (i : I) :
    markedOrder mark order t (mark i)=order t i := by
  classical
  simp only [markedOrder,dif_pos (show ∃ a,mark a=mark i from ⟨i,rfl⟩)]
  congr 1
  exact hinj (Classical.choose_spec (show ∃ a,mark a=mark i from ⟨i,rfl⟩))

/-- The numerical allocation is performed for the exact depth-to-group map,
not an unrelated group map chosen during simultaneous approximation. -/
theorem eventually_marked_corrected
    (name : Fin q → Fin m) (mark : I → Fin q) (hinj : Function.Injective mark)
    (order : ℕ → I → ℕ) (S : ℕ → Fin m → ℕ) (X : ℕ → ℝ)
    (C : ℕ → ℕ) (E : ℕ → ℝ) (hq : 0<q)
    (free : ∀ g,∃ j,name j=g ∧ ∀ i,mark i≠j)
    (hX : Tendsto X atTop atTop)
    (hC : (fun t => (C t:ℝ)) =o[atTop] X) (hE : E =o[atTop] X)
    (herr : ∀ᶠ t in atTop,∀ g,
      |(S t g:ℝ)-(∑ j,if name j=g then (1:ℝ) else 0)*X t|≤epsilon m*X t+E t) :
    ∀ᶠ t in atTop,∃ H : ℕ,∃ p : Fin q → ℕ,∃ d : Fin m → ℤ,
      Nonempty (CorrectedComparableBaseline name H p (S t) d) ∧
      (∀ j,p j≤1) ∧ (∀ i,order t i%2=p (mark i)%2) ∧
      100*((q:ℝ)+1)^2*((C t:ℝ)+1)+200*((m:ℝ)+1)^2*
        (∑ g,|(d g:ℝ)|)≤(H/q:ℕ) := by
  classical
  have covers : Function.Surjective name := fun g => by
    obtain ⟨j,hj,_⟩ := free g
    exact ⟨j,hj⟩
  have hmq : m≤q := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective name covers
  have hfree : ∀ g,∃ j,name j=g ∧ ¬∃ i,mark i=j := by
    intro g
    obtain ⟨j,hj,hn⟩ := free g
    exact ⟨j,hj,fun ⟨i,hi⟩ => hn i hi⟩
  filter_upwards [eventually_exists_marked_allocation name (fun j => ∃ i,mark i=j)
    (markedOrder mark order) S X (fun t => (C t:ℝ)) E hq hmq hfree hX hC hE herr]
    with t ht
  obtain ⟨p,hp,hm,hpar,htotal,_,_,hw⟩ := ht
  refine ⟨budget p (S t),p,deficit name (budget p (S t)) p (S t),
    corrected_of_compound_reserve name _ p (S t) (C t:ℝ) hq covers (Nat.cast_nonneg _)
      hpar htotal hw,hp,?_,hw⟩
  intro i
  have hh := hm (mark i) ⟨i,rfl⟩
  rw [markedOrder_apply mark hinj] at hh
  rw [hh,Nat.mod_mod]

/-- Simultaneous approximation controls every exact naming with the chosen
group multiplicities. This avoids tying the eventual proof to an auxiliary
ordering of pieces. -/
theorem exists_scale_for_every_name
    (S : ℕ → Fin m → ℕ) (major : ℕ → ℝ) (C : ℕ → ℕ) (v : Fin m → ℝ)
    (hv : ∀ g,0<v g) (hmajor : Tendsto major atTop atTop)
    (hlim : ∀ g,Tendsto (fun t => (S t g:ℝ)/major t) atTop (nhds (v g)))
    (hC : (fun t => (C t:ℝ)) =o[atTop] major) :
    ∃ k : Fin m → ℕ,(∀ g,6≤k g) ∧ (∀ g,k g%2=0) ∧
      ∃ X E : ℕ → ℝ,Tendsto X atTop atTop ∧
        (fun t => (C t:ℝ)) =o[atTop] X ∧ E =o[atTop] X ∧
        ∀ (q : ℕ) (name : Fin q → Fin m),
          (∀ g,(∑ j,if name j=g then (1:ℕ) else 0)=k g) →
          ∀ᶠ t in atTop,∀ g,
            |(S t g:ℝ)-(∑ j,if name j=g then (1:ℝ) else 0)*X t|≤epsilon m*X t+E t := by
  obtain ⟨K,hK,k,hk,heven,_,name,_,hcount,hX,hCX,E,hE,_,herr⟩ :=
    exists_fixed_scale_parameters_six S major (fun t => (C t:ℝ)) v hv hmajor hlim hC 0
  refine ⟨k,hk,fun g => Nat.even_iff.mp (heven g),fun t => major t/(K:ℝ),E,hX,hCX,hE,?_⟩
  intro q name' hcount'
  filter_upwards [herr] with t ht
  intro g
  have hr : (∑ j,if name' j=g then (1:ℝ) else 0)=(k g:ℝ) := by
    exact_mod_cast hcount' g
  rw [hr,← hcount g]
  exact ht g

end ExactPath.FourLeafPattern
