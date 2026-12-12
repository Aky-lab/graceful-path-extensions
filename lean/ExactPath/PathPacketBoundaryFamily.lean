import ExactPath.PathPacketFeasibility
import ExactPath.PathPacketBoundary

/-! The eventual arithmetic decision applied to actual alpha-path states.
All family hypotheses below are arithmetic identities of sizes, incidences and
bridge shifts. None postulates the existence of any labeling. -/
namespace ExactPath.QuotientPacket
open ExactPath.PathPacketBoundary

universe u
variable {I : Type u} {Q : SimpleGraph I} {r : I}

/-- A tail of prescribed schemes with fixed parities and affine band widths and
bridge shifts. A threshold permits arbitrary signed order corrections. -/
structure AffinePathFamily (E : RootedEdgeEncoding Q r) where
  scheme : ℕ → PathPacketScheme E
  threshold : ℕ
  widthOffset : I → ℤ
  shiftSlope : ∀ i,i≠r → ℤ
  shiftOffset : ∀ i,i≠r → ℤ
  preserve : ∀ i,i≠r → Bool
  odd : I → Bool
  width_eq : ∀ a,threshold≤a → ∀ i,
    ((((scheme a).order i+1)/2:ℕ):ℤ)=(a:ℤ)+widthOffset i
  shift_eq : ∀ a,threshold≤a → ∀ i (hi : i≠r),
    (scheme a).shift i hi=shiftSlope i hi*(a:ℤ)+shiftOffset i hi
  preserve_iff : ∀ a,threshold≤a → ∀ i (hi : i≠r),
    ((scheme a).entry (E.parent i)=(scheme a).exitPort i hi ∨
      (scheme a).order (E.parent i)%2=0) ↔ preserve i hi=true
  odd_iff : ∀ a,threshold≤a → ∀ i,(scheme a).order i%2=1 ↔ odd i=true

/-- The bivariate integer form has root slope exactly +1 or -1. -/
structure SignedPacketForm where
  sign : ℤ
  drift : ℤ
  offset : ℤ
  sign_eq : sign=1 ∨ sign= -1

namespace SignedPacketForm

def eval (f : SignedPacketForm) (a : ℕ) (R : ℤ) : ℤ :=
  f.sign*R+f.drift*(a:ℤ)+f.offset

def root : SignedPacketForm := ⟨1,0,0,Or.inl rfl⟩

def next (f : SignedPacketForm) (keep : Bool) (b h c : ℤ) : SignedPacketForm :=
  if keep then ⟨f.sign,f.drift+h,f.offset+c,f.sign_eq⟩ else
    ⟨-f.sign,1-f.drift+h,b-1-f.offset+c, by
      rcases f.sign_eq with hs | hs
      · right; omega
      · left; omega⟩

theorem eval_next (f : SignedPacketForm) (keep : Bool) (b h c : ℤ) (a : ℕ) (R : ℤ) :
    (f.next keep b h c).eval a R=
      (if keep then f.eval a R else (a:ℤ)+b-1-f.eval a R)+h*(a:ℤ)+c := by
  cases keep <;> simp only [next,eval,Bool.false_eq_true,if_false,if_true] <;> ring

end SignedPacketForm

namespace AffinePathFamily
variable {E : RootedEdgeEncoding Q r} (F : AffinePathFamily E)

noncomputable def form : I → SignedPacketForm :=
  propagate E (fun _ => SignedPacketForm) SignedPacketForm.root (fun i hi f =>
    f.next (F.preserve i hi) (F.widthOffset (E.parent i))
      (F.shiftSlope i hi) (F.shiftOffset i hi))

@[simp] theorem form_root : F.form r=SignedPacketForm.root :=
  propagate_root E (fun _ => SignedPacketForm) SignedPacketForm.root _

/-- Every actual entry coordinate has the claimed signed bivariate form. -/
theorem form_coordinate (a : ℕ) (ha : F.threshold≤a) (R : ℤ) (i : I) :
    (F.form i).eval a R=(F.scheme a).coordinate R i := by
  induction i using (measure E.rank).wf.induction with
  | h i ih =>
    by_cases hi : i=r
    · subst i
      rw [F.form_root,(F.scheme a).coordinate_root]
      simp [SignedPacketForm.eval,SignedPacketForm.root]
    · rw [form,propagate_child _ _ _ _ i hi,SignedPacketForm.eval_next,
        (F.scheme a).coordinate_child R i hi,F.shift_eq a ha i hi]
      change (if F.preserve i hi then (F.form (E.parent i)).eval a R else
        _-(F.form (E.parent i)).eval a R)+_+_=_
      rw [ih (E.parent i) (E.parent_lt i hi)]
      unfold physicalTransmission
      simp only [F.preserve_iff a ha i hi,F.width_eq a ha]
      split_ifs <;> ring

noncomputable def constraint (i : I) : Constraint :=
  Constraint.ofSign (F.form i).sign (F.form i).drift (F.form i).offset
    (F.widthOffset i) (F.odd i)

theorem constraint_rank (i : I) (a : ℕ) (R : ℤ) :
    (F.constraint i).rank a R=(F.form i).eval a R :=
  ofSign_rank _ _ _ _ _ (F.form i).sign_eq _ _

theorem constraint_valid_iff (a : ℕ) (ha : F.threshold≤a) (R : ℤ) (i : I) :
    (F.constraint i).Valid a R ↔
      IntEndpointAllowed ((F.scheme a).order i) ((F.scheme a).coordinate R i) := by
  rw [intEndpointAllowed_range_midpoint ((F.scheme a).order_ge_two i)]
  unfold Constraint.Valid Constraint.InRange
  rw [F.constraint_rank,F.form_coordinate a ha]
  change (0≤_ ∧ _≤(a:ℤ)+F.widthOffset i-1) ∧
      (F.odd i=true → 2*(F.scheme a).coordinate R i≠(a:ℤ)+F.widthOffset i-1) ↔ _
  simp only [F.width_eq a ha,F.odd_iff a ha]
  constructor
  · rintro ⟨⟨hl,hu⟩,hm⟩
    exact ⟨hl,by omega,hm⟩
  · rintro ⟨hl,hu,hm⟩
    exact ⟨⟨hl,by omega⟩,hm⟩

variable [Fintype I]

noncomputable def constraints : List Constraint :=
  (Finset.univ.toList : List I).map F.constraint

theorem forall_constraints (P : Constraint → Prop) :
    (∀ q ∈ F.constraints,P q) ↔ ∀ i,P (F.constraint i) := by
  classical
  simp [constraints]

/-- Exact finite arithmetic semantics for actual alpha states, on every
parameter at or beyond the arithmetic validity threshold. -/
theorem feasible_iff_valid (a : ℕ) (ha : F.threshold≤a) (R : ℤ) :
    (F.scheme a).Feasible R ↔ Valid (F.widthOffset r) F.constraints a R := by
  rw [(F.scheme a).feasible_iff]
  have hc : (∀ i,IntEndpointAllowed ((F.scheme a).order i)
      ((F.scheme a).coordinate R i)) ↔ ∀ i,(F.constraint i).Valid a R := by
    simp_rw [F.constraint_valid_iff a ha]
  rw [hc]
  constructor
  · intro hh
    refine ⟨⟨?_,?_⟩,?_⟩
    · have hr := (hh r).1
      dsimp only [Constraint.InRange] at hr
      rw [F.constraint_rank,F.form_coordinate a ha,(F.scheme a).coordinate_root] at hr
      exact hr
    · exact (F.forall_constraints (fun q => q.InRange a R)).mpr (fun i => (hh i).1)
    · exact (F.forall_constraints (fun q => q.excludeMidpoint=true →
        2*q.rank a R≠(a:ℤ)+q.widthOffset-1)).mpr (fun i => (hh i).2)
  · intro hh i
    exact ⟨(F.forall_constraints _).mp hh.1.2 i,(F.forall_constraints _).mp hh.2 i⟩

/-- Eventual predicates are unchanged by discarding a finite initial interval. -/
theorem eventually_congr_tail {P Q : ℕ → Prop}
    (h : ∀ a,F.threshold≤a → (P a ↔ Q a)) : Eventually P ↔ Eventually Q := by
  constructor
  · rintro ⟨N,hN⟩
    exact ⟨max N F.threshold,fun a ha => (h a (le_trans (le_max_right _ _) ha)).mp
      (hN a (le_trans (le_max_left _ _) ha))⟩
  · rintro ⟨N,hN⟩
    exact ⟨max N F.threshold,fun a ha => (h a (le_trans (le_max_right _ _) ha)).mpr
      (hN a (le_trans (le_max_left _ _) ha))⟩

theorem eventually_feasible_iff :
    Eventually (fun a => ∃ R,(F.scheme a).Feasible R) ↔
      Eventually (fun a => ∃ R,Valid (F.widthOffset r) F.constraints a R) :=
  F.eventually_congr_tail (fun a ha => by simp_rw [F.feasible_iff_valid a ha])

/-- A fixed path-packet scheme family eventually always succeeds or eventually
always fails. This concerns this prescribed family, not unrestricted gracefulness. -/
theorem eventually_all_or_none :
    Eventually (fun a => ∃ R,(F.scheme a).Feasible R) ∨
      Eventually (fun a => ¬∃ R,(F.scheme a).Feasible R) := by
  rcases PathPacketBoundary.eventually_all_or_none (F.widthOffset r) F.constraints with h | h
  · exact Or.inl (F.eventually_feasible_iff.mpr h)
  · apply Or.inr
    exact (F.eventually_congr_tail (fun a ha => by simp_rw [F.feasible_iff_valid a ha])).mpr h

/-- Only the two limiting root slopes 0 and 1 need be tested. -/
theorem eventual_feasible_iff_boundary :
    Eventually (fun a => ∃ R,(F.scheme a).Feasible R) ↔
      ∃ t c : ℤ,(t=0 ∨ t=1) ∧
        Eventually (fun a => (F.scheme a).Feasible (t*(a:ℤ)+c)) := by
  rw [F.eventually_feasible_iff,PathPacketBoundary.eventual_feasible_iff_boundary]
  constructor
  · rintro ⟨t,c,ht,hh⟩
    refine ⟨t,c,ht,?_⟩
    exact (F.eventually_congr_tail (fun a ha => F.feasible_iff_valid a ha _)).mpr hh
  · rintro ⟨t,c,ht,hh⟩
    refine ⟨t,c,ht,?_⟩
    exact (F.eventually_congr_tail (fun a ha => F.feasible_iff_valid a ha _)).mp hh

/-- Explicit half-line tests on the actual propagated endpoint slopes and
intercepts; midpoint obstructions vanish automatically on an affine boundary. -/
theorem eventual_feasible_iff_two_slope_test :
    Eventually (fun a => ∃ R,(F.scheme a).Feasible R) ↔
      ∃ t c : ℤ,(t=0 ∨ t=1) ∧
        CoefficientsInRange (F.widthOffset r) ⟨t,c⟩ ∧
        ∀ i,CoefficientsInRange (F.widthOffset i)
          ((F.constraint i).along ⟨t,c⟩) := by
  rw [F.eventually_feasible_iff,PathPacketBoundary.eventual_feasible_iff_two_slope_test]
  simp_rw [F.forall_constraints]
  rfl

end AffinePathFamily
end ExactPath.QuotientPacket
