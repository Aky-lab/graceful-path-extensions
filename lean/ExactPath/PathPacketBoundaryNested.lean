import ExactPath.PathPacketFeasibilityNested
import ExactPath.PathPacketBoundaryFamily

namespace ExactPath.QuotientPacket
open scoped BigOperators

/-- Adding two vertices preserves endpoint-band incidence. -/
theorem tipBand_add_twice (a n : ℕ) (low p : Bool) :
    tipBand (2*a+n) low p=tipBand n low p := by
  have h : (2*a+n)%2=n%2 := by omega
  simp only [tipBand,h]

theorem list_sum_map_add (a : ℕ) (l : List ℕ) :
    (l.map (fun x => a+x)).sum=a*l.length+l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih]; ring

variable {h : ℕ} {Q : SimpleGraph (Fin (h+1))} {r : Fin (h+1)}
  {E : RootedEdgeEncoding Q r}
namespace NestedPathScheme
variable (S : NestedPathScheme E)

/-- The full fixed-offset tail, increasing every packet order by `2a`. -/
def grow (a : ℕ) : NestedPathScheme E where
  order i := 2*a+S.order i
  order_ge_two i := by have := S.order_ge_two i; omega
  firstLow := S.firstLow
  entry := S.entry
  exitPort := S.exitPort
  assignment := S.assignment

@[simp] theorem grow_lowWidth (a : ℕ) (i : Fin (h+1)) :
    (S.grow a).lowWidth i=a+S.lowWidth i := by
  dsimp [grow,lowWidth]
  split_ifs <;> omega

@[simp] theorem grow_highWidth (a : ℕ) (i : Fin (h+1)) :
    (S.grow a).highWidth i=a+S.highWidth i := by
  dsimp [grow,highWidth]
  split_ifs <;> omega

@[simp] theorem grow_block (a : ℕ) (i : Fin (h+1)) (p : Bool) :
    (S.grow a).block i p=S.block i p := by
  simp only [block,grow,tipBand_add_twice]

theorem grow_physicalWidths (a : ℕ) :
    NestedPacket.physicalWidths (S.grow a).lowWidth (S.grow a).highWidth=
      (NestedPacket.physicalWidths S.lowWidth S.highWidth).map (fun x => a+x) := by
  simp only [NestedPacket.physicalWidths,List.map_append,List.map_reverse,List.map_ofFn]
  congr 2 <;> congr 1 <;> funext i
  · exact S.grow_lowWidth a i
  · exact S.grow_highWidth a i

@[simp] theorem grow_start (a : ℕ) (i : Fin (h+1)) (p : Bool) :
    (S.grow a).start i p=a*S.block i p+S.start i p := by
  simp only [start,S.grow_block,S.grow_physicalWidths,← List.map_take,list_sum_map_add]
  have hb := blockAt_lt i (tipBand (S.order i) (S.firstLow i) p)
  change S.block i p<2*(h+1) at hb
  have hl : (NestedPacket.physicalWidths S.lowWidth S.highWidth).length=2*(h+1) := by
    simp [NestedPacket.physicalWidths]; omega
  rw [List.length_take,hl,Nat.min_eq_left hb.le]

def innerCount (e : Q.edgeSet) : ℕ :=
  (Finset.univ.filter (fun j : Fin (h+1) => (S.assignment e).castSucc<j)).card

@[simp] theorem grow_vacancy (a : ℕ) (e : Q.edgeSet) :
    (S.grow a).vacancy e=2*a*S.innerCount e+S.vacancy e := by
  simp only [vacancy,NestedPacket.innerOrder,grow,Finset.sum_add_distrib,
    Finset.sum_const,nsmul_eq_mul,innerCount]
  norm_cast
  ring

def growthSlope (i : Fin (h+1)) (hi : i≠r) : ℤ :=
  (S.block (E.parent i) (S.exitPort i hi):ℤ)-S.block i (S.entry i)+
    if S.toScheme.forward i hi then ((2*S.innerCount (E.edge ⟨i,hi⟩):ℕ):ℤ)
    else -((2*S.innerCount (E.edge ⟨i,hi⟩):ℕ):ℤ)

@[simp] theorem grow_forward (a : ℕ) (i : Fin (h+1)) (hi : i≠r) :
    (S.grow a).toScheme.forward i hi=S.toScheme.forward i hi := by
  change decide ((S.grow a).block (E.parent i) (S.exitPort i hi)<
    (S.grow a).block i (S.entry i))=_
  rw [S.grow_block,S.grow_block]
  rfl

theorem grow_shift (a : ℕ) (i : Fin (h+1)) (hi : i≠r) :
    (S.grow a).toScheme.shift i hi=S.growthSlope i hi*(a:ℤ)+S.toScheme.shift i hi := by
  change ((S.grow a).start (E.parent i) (S.exitPort i hi):ℤ)-
      (S.grow a).start i (S.entry i)+
      (if (S.grow a).toScheme.forward i hi then ((S.grow a).vacancy (E.edge ⟨i,hi⟩):ℤ)
        else -((S.grow a).vacancy (E.edge ⟨i,hi⟩):ℤ))=_
  rw [S.grow_start,S.grow_start,S.grow_vacancy,S.grow_forward]
  unfold growthSlope PathPacketScheme.shift
  change _=(_+(if S.toScheme.forward i hi then _ else _))*(a:ℤ)+
    ((S.start (E.parent i) (S.exitPort i hi):ℤ)-S.start i (S.entry i)+
      (if S.toScheme.forward i hi then (S.vacancy (E.edge ⟨i,hi⟩):ℤ)
        else -(S.vacancy (E.edge ⟨i,hi⟩):ℤ)))
  split_ifs <;> push_cast <;> ring

/-- Every concrete nested layout automatically satisfies the affine-family
laws. The proof uses its actual block-prefix and vacancy sums. -/
def affineFamily : AffinePathFamily E where
  scheme a := (S.grow a).toScheme
  threshold := 0
  widthOffset i := ((S.order i+1)/2:ℕ)
  shiftSlope := S.growthSlope
  shiftOffset := S.toScheme.shift
  preserve i hi := decide (S.entry (E.parent i)=S.exitPort i hi ∨ S.order (E.parent i)%2=0)
  odd i := decide (S.order i%2=1)
  width_eq a _ i := by
    change (((2*a+S.order i+1)/2:ℕ):ℤ)=(a:ℤ)+((S.order i+1)/2:ℕ)
    have hh : (2*a+S.order i+1)/2=a+(S.order i+1)/2 := by omega
    rw [hh,Nat.cast_add]
  shift_eq a _ i hi := S.grow_shift a i hi
  preserve_iff a _ i hi := by
    change (S.entry (E.parent i)=S.exitPort i hi ∨ (2*a+S.order (E.parent i))%2=0) ↔ _
    have hh : (2*a+S.order (E.parent i))%2=S.order (E.parent i)%2 := by omega
    simp [hh]
  odd_iff a _ i := by
    change (2*a+S.order i)%2=1 ↔ _
    have hh : (2*a+S.order i)%2=S.order i%2 := by omega
    simp [hh]

theorem grow_feasible_iff (a : ℕ) (R : ℤ) :
    (S.grow a).Feasible R ↔ (S.affineFamily.scheme a).Feasible R := by
  change (∃ F,(S.grow a).Realizes R F) ↔ ∃ F,(S.grow a).toScheme.Realizes R F
  simp_rw [(S.grow a).realizes_iff]

/-- Full eventual decision for actual fixed nested alpha-path constructions. -/
theorem grow_eventually_all_or_none :
    PathPacketBoundary.Eventually (fun a => ∃ R,(S.grow a).Feasible R) ∨
      PathPacketBoundary.Eventually (fun a => ¬∃ R,(S.grow a).Feasible R) := by
  have hh := S.affineFamily.eventually_all_or_none
  simpa only [← S.grow_feasible_iff] using hh

theorem grow_eventual_two_slope :
    PathPacketBoundary.Eventually (fun a => ∃ R,(S.grow a).Feasible R) ↔
      ∃ t c : ℤ,(t=0 ∨ t=1) ∧
        PathPacketBoundary.Eventually (fun a => (S.grow a).Feasible (t*(a:ℤ)+c)) := by
  have hh := S.affineFamily.eventual_feasible_iff_boundary
  simpa only [← S.grow_feasible_iff] using hh

/-- The complete coefficient half-line test, instantiated with the actual
prefix-sum bridge coefficients of this nested layout. -/
theorem grow_eventual_two_slope_test :
    PathPacketBoundary.Eventually (fun a => ∃ R,(S.grow a).Feasible R) ↔
      ∃ t c : ℤ,(t=0 ∨ t=1) ∧
        PathPacketBoundary.CoefficientsInRange (S.affineFamily.widthOffset r) ⟨t,c⟩ ∧
        ∀ i,PathPacketBoundary.CoefficientsInRange (S.affineFamily.widthOffset i)
          ((S.affineFamily.constraint i).along ⟨t,c⟩) := by
  simpa only [← S.grow_feasible_iff] using S.affineFamily.eventual_feasible_iff_two_slope_test

/-- Taking any finite list of pair placements, side choices and vacancy
assignments preserves the eventual decision. -/
theorem finite_growing_schemes_all_or_none (schemes : List (NestedPathScheme E)) :
    PathPacketBoundary.Eventually (fun a => ∃ S ∈ schemes,∃ R,(S.grow a).Feasible R) ∨
      PathPacketBoundary.Eventually (fun a => ¬∃ S ∈ schemes,∃ R,(S.grow a).Feasible R) :=
  PathPacketBoundary.eventually_finite_union schemes _
    (fun S _ => S.grow_eventually_all_or_none)

end NestedPathScheme
/-- Every collection of signed fixed corrections `dᵢ` admits a common tail
whose packet orders have the concrete nonnegative growth form above. Thus
negative corrections impose no extra eventual restriction. -/
theorem signed_order_offsets_tail {J : Type*} [Fintype J] (d : J → ℤ) :
    ∃ A : ℕ,∃ k : J → ℕ,(∀ i,2≤k i) ∧ ∀ a i,
      (2*((A+a:ℕ):ℤ)+d i).toNat=2*a+k i := by
  classical
  let B : ℕ := ∑ i,(d i).natAbs
  let A := B+2
  have hd (i : J) : -(B:ℤ)≤d i := by
    have hh : (d i).natAbs≤B :=
      Finset.single_le_sum (f := fun j : J => (d j).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hl : -((d i).natAbs:ℤ)≤d i := by
      simpa only [Int.natCast_natAbs] using neg_abs_le (d i)
    omega
  have hk (i : J) : 2≤2*(A:ℤ)+d i := by
    have := hd i
    dsimp [A]
    omega
  refine ⟨A,fun i => (2*(A:ℤ)+d i).toNat,?_,?_⟩
  · intro i
    change 2≤(2*(A:ℤ)+d i).toNat
    have hh := hk i
    have ht := Int.toNat_of_nonneg (show 0≤2*(A:ℤ)+d i by omega)
    omega
  · intro a i
    have hh := hk i
    have ht := Int.toNat_of_nonneg (show 0≤2*(A:ℤ)+d i by omega)
    push_cast
    omega

end ExactPath.QuotientPacket
