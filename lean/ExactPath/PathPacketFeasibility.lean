import ExactPath.PathPhysicalTransmission
import ExactPath.QuotientPacketRecursion

/-! Exact feasibility of a prescribed rooted path-packet scheme. The semantic
states are actual alpha indexings, rather than independent endpoint choices.
A scheme includes its signed bridge direction; nested block layouts instantiate
its starts and bridge data without any local realization hypothesis. -/
namespace ExactPath.QuotientPacket

/-- Integer-coordinate version of the exact endpoint condition for orders ≥2. -/
def IntEndpointAllowed (n : ℕ) (x : ℤ) : Prop :=
  0 ≤ x ∧ x < ((n+1)/2 : ℕ) ∧ (n : ℤ) ≠ 4*x+1

theorem intEndpointAllowed_iff {n : ℕ} (hn : 2≤n) (x : ℤ) :
    IntEndpointAllowed n x ↔ 0≤x ∧ AllowedPathEndpoint n x.toNat := by
  unfold IntEndpointAllowed AllowedPathEndpoint
  constructor
  · rintro ⟨hx,hw,hm⟩
    have ht := Int.toNat_of_nonneg hx
    refine ⟨hx,by omega,?_⟩
    right
    omega
  · rintro ⟨hx,hw,hm⟩
    have ht := Int.toNat_of_nonneg hx
    refine ⟨hx,by omega,?_⟩
    rcases hm with hm | hm <;> omega

/-- The sole excluded coordinate is the integral midpoint of an odd path. -/
theorem intEndpointAllowed_range_midpoint {n : ℕ} (hn : 2≤n) (x : ℤ) :
    IntEndpointAllowed n x ↔
      0≤x ∧ x<((n+1)/2 : ℕ) ∧
      (n%2=1 → 2*x≠(((n+1)/2 : ℕ):ℤ)-1) := by
  unfold IntEndpointAllowed
  omega

universe u
variable {I : Type u} {Q : SimpleGraph I} {r : I}

/-- Fixed local class orientations, endpoint incidences, block starts, vacant
lengths, and directions. No parity restriction is imposed on bridge bands. -/
structure PathPacketScheme (E : RootedEdgeEncoding Q r) where
  order : I → ℕ
  order_ge_two : ∀ i, 2≤order i
  firstLow : I → Bool
  entry : I → Bool
  exitPort : ∀ i, i≠r → Bool
  start : I → Bool → ℕ
  vacancy : ∀ i, i≠r → ℕ
  forward : ∀ i, i≠r → Bool

namespace PathPacketScheme
variable {E : RootedEdgeEncoding Q r} (S : PathPacketScheme E)

theorem order_pos (i : I) : 0<S.order i := lt_of_lt_of_le (by decide) (S.order_ge_two i)

abbrev State (i : I) := PathState (S.order i) (S.order_pos i) (S.firstLow i)

def shift (i : I) (hi : i≠r) : ℤ :=
  (S.start (E.parent i) (S.exitPort i hi):ℤ)-S.start i (S.entry i) +
    if S.forward i hi then (S.vacancy i hi:ℤ) else -(S.vacancy i hi:ℤ)

/-- Propagation takes place on the actual rooted quotient tree. -/
noncomputable def coordinate (R : ℤ) : I → ℤ :=
  propagate E (fun _ => ℤ) R (fun i hi x =>
    physicalTransmission (S.order (E.parent i)) (S.entry (E.parent i))
      (S.exitPort i hi) x + S.shift i hi)

@[simp] theorem coordinate_root (R : ℤ) : S.coordinate R r=R :=
  propagate_root E (fun _ => ℤ) R _

theorem coordinate_child (R : ℤ) (i : I) (hi : i≠r) :
    S.coordinate R i =
      physicalTransmission (S.order (E.parent i)) (S.entry (E.parent i))
        (S.exitPort i hi) (S.coordinate R (E.parent i)) + S.shift i hi :=
  propagate_child E (fun _ => ℤ) R _ i hi

/-- These equations use actual endpoint coordinates of complete alpha states.
Repeated uses of the same exit endpoint refer to the same state and coordinate. -/
def Realizes (R : ℤ) (F : ∀ i, S.State i) : Prop :=
  ((F r).coord (S.entry r):ℤ)=R ∧ ∀ i (hi : i≠r),
    ((F i).coord (S.entry i):ℤ)=
      ((F (E.parent i)).coord (S.exitPort i hi):ℤ)+S.shift i hi

def Feasible (R : ℤ) : Prop := ∃ F : ∀ i, S.State i, S.Realizes R F

theorem realizes_coordinate {R : ℤ} {F : ∀ i, S.State i}
    (hF : S.Realizes R F) (i : I) :
    ((F i).coord (S.entry i):ℤ)=S.coordinate R i := by
  induction i using (measure E.rank).wf.induction with
  | h i ih =>
    by_cases hi : i=r
    · subst i
      simpa using hF.1
    · rw [S.coordinate_child R i hi, hF.2 i hi,
        (F (E.parent i)).transmission, ih (E.parent i) (E.parent_lt i hi)]

/-- Exact iff criterion. There is no assumption of a global lift or a local
oracle: both directions follow from the exact path endpoint theorem. -/
theorem feasible_iff (R : ℤ) : S.Feasible R ↔
    ∀ i, IntEndpointAllowed (S.order i) (S.coordinate R i) := by
  classical
  constructor
  · rintro ⟨F,hF⟩ i
    rw [← S.realizes_coordinate hF i]
    apply (intEndpointAllowed_iff (S.order_ge_two i) _).mpr
    refine ⟨by positivity,?_⟩
    simpa using path_tip_endpoint_allowed (S.order_pos i) (F i).indexing (S.entry i)
  · intro h
    have hlocal (i : I) : ∃ F : S.State i,
        (F.coord (S.entry i):ℤ)=S.coordinate R i := by
      have hh := (intEndpointAllowed_iff (S.order_ge_two i) _).mp (h i)
      obtain ⟨F,hF⟩ := PathState.realize_exact (S.order i)
        (S.coordinate R i).toNat (S.order_pos i) (S.firstLow i) (S.entry i) hh.2
      exact ⟨F,by rw [hF,Int.toNat_of_nonneg hh.1]⟩
    choose F hF using hlocal
    refine ⟨F,?_,?_⟩
    · simpa using hF r
    · intro i hi
      rw [hF i,S.coordinate_child R i hi,(F (E.parent i)).transmission,hF]

/-- Every feasible state realizes the literal requested bridge distance. -/
theorem realizes_bridge {R : ℤ} {F : ∀ i, S.State i}
    (hF : S.Realizes R F) (i : I) (hi : i≠r) :
    |((S.start i (S.entry i):ℤ)+(F i).coord (S.entry i))-
      ((S.start (E.parent i) (S.exitPort i hi):ℤ)+
        (F (E.parent i)).coord (S.exitPort i hi))|=S.vacancy i hi := by
  rw [hF.2 i hi]
  convert trial_realizes ((F (E.parent i)).coord (S.exitPort i hi))
      (S.start (E.parent i) (S.exitPort i hi)) (S.start i (S.entry i))
      (S.vacancy i hi) (S.forward i hi) using 1 <;>
    congr 1 <;> simp only [trial,shift] <;> ring

end PathPacketScheme

/-- A root-coordinate affine form whose slope is exactly plus or minus one. -/
structure SignedRootAffine where
  slope : ℤ
  offset : ℤ
  slope_sign : slope=1 ∨ slope= -1

namespace SignedRootAffine

def eval (f : SignedRootAffine) (R : ℤ) : ℤ := f.slope*R+f.offset

def root : SignedRootAffine := ⟨1,0,Or.inl rfl⟩

def transmit (f : SignedRootAffine) (n : ℕ) (p q : Bool) (d : ℤ) :
    SignedRootAffine :=
  if p=q ∨ n%2=0 then ⟨f.slope,f.offset+d,f.slope_sign⟩ else
    ⟨-f.slope,(((n+1)/2:ℕ):ℤ)-1-f.offset+d, by
      rcases f.slope_sign with h | h
      · right; omega
      · left; omega⟩

theorem eval_transmit (f : SignedRootAffine) (n : ℕ) (p q : Bool) (d R : ℤ) :
    (f.transmit n p q d).eval R=physicalTransmission n p q (f.eval R)+d := by
  unfold transmit physicalTransmission eval
  split_ifs <;> dsimp <;> ring

end SignedRootAffine

namespace PathPacketScheme
variable {E : RootedEdgeEncoding Q r} (S : PathPacketScheme E)

noncomputable def affine : I → SignedRootAffine :=
  propagate E (fun _ => SignedRootAffine) SignedRootAffine.root (fun i hi f =>
    f.transmit (S.order (E.parent i)) (S.entry (E.parent i))
      (S.exitPort i hi) (S.shift i hi))

theorem affine_eval (R : ℤ) (i : I) : (S.affine i).eval R=S.coordinate R i := by
  induction i using (measure E.rank).wf.induction with
  | h i ih =>
    by_cases hi : i=r
    · subst i
      rw [affine,propagate_root,S.coordinate_root]
      simp [SignedRootAffine.eval,SignedRootAffine.root]
    · rw [affine,propagate_child _ _ _ _ i hi,SignedRootAffine.eval_transmit,
        S.coordinate_child R i hi]
      change physicalTransmission _ _ _ ((S.affine (E.parent i)).eval R)+_=_
      rw [ih (E.parent i) (E.parent_lt i hi)]

/-- Finite exact affine range and excluded-midpoint test for this scheme,
not a necessity statement about other graceful layouts. -/
theorem feasible_iff_affine (R : ℤ) : S.Feasible R ↔ ∀ i,
    0≤(S.affine i).eval R ∧ (S.affine i).eval R<((S.order i+1)/2:ℕ) ∧
      (S.order i%2=1 → 2*(S.affine i).eval R≠(((S.order i+1)/2:ℕ):ℤ)-1) := by
  rw [S.feasible_iff]
  simp_rw [S.affine_eval,intEndpointAllowed_range_midpoint (S.order_ge_two _)]

/-- Each endpoint, including any reused outgoing endpoint, has signed affine
coordinate whenever the scheme is realized. -/
theorem realized_port_affine {R : ℤ} {F : ∀ i, S.State i}
    (hF : S.Realizes R F) (i : I) (p : Bool) :
    ((F i).coord p:ℤ)=
      ((S.affine i).transmit (S.order i) (S.entry i) p 0).eval R := by
  rw [SignedRootAffine.eval_transmit,add_zero,(F i).transmission,
    S.realizes_coordinate hF i,S.affine_eval]

end PathPacketScheme
end ExactPath.QuotientPacket
