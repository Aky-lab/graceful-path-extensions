import ExactPath.PathPacketBoundaryInterior

/-! A literal three-packet boundary realization with a vacancy assignment
incompatible with the usual quotient-number differences. -/
namespace ExactPath.QuotientPacket.BoundaryExample

/-- Physical packet depths are A=0, C=1, B=2. The quotient path is A-B-C. -/
def quotient : SimpleGraph (Fin 3) where
  Adj i j := (i=0 ∧ j=2) ∨ (i=2 ∧ j=0) ∨ (i=2 ∧ j=1) ∨ (i=1 ∧ j=2)
  symm := by intro i j; tauto
  loopless := ⟨by intro i; fin_cases i <;> simp⟩

def encoding : RootedEdgeEncoding quotient 0 where
  parent := ![0,2,0]
  rank := ![0,2,1]
  rank_injective := by intro i j; fin_cases i <;> fin_cases j <;> decide
  root_rank := rfl
  parent_root := rfl
  parent_lt := by intro i hi; fin_cases i <;> simp_all
  adj_iff := by intro i j; fin_cases i <;> fin_cases j <;> simp [quotient]

def nonroots : Fin 2 ≃ {i : Fin 3 // i≠0} where
  toFun i := ⟨![2,1] i,by fin_cases i <;> decide⟩
  invFun i := if i.val=2 then 0 else 1
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by
    rintro ⟨i,hi⟩
    apply Subtype.ext
    fin_cases i
    · exact (hi rfl).elim
    · rfl
    · rfl

noncomputable def assignment : quotient.edgeSet ≃ Fin 2 :=
  encoding.edgeEquiv.symm.trans nonroots.symm

@[simp] theorem assignment_two : assignment (encoding.edge ⟨2,by decide⟩)=0 := by
  change nonroots.symm (encoding.edgeEquiv.symm (encoding.edgeEquiv ⟨2,by decide⟩))=0
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem assignment_one : assignment (encoding.edge ⟨1,by decide⟩)=1 := by
  change nonroots.symm (encoding.edgeEquiv.symm (encoding.edgeEquiv ⟨1,by decide⟩))=1
  rw [Equiv.symm_apply_apply]
  rfl

noncomputable def scheme : NestedPathScheme encoding where
  order := ![3,2,2]
  order_ge_two := by intro i; fin_cases i <;> decide
  firstLow := ![true,true,false]
  entry := fun _ => true
  exitPort := fun _ _ => true
  assignment := assignment

@[simp] theorem block_zero : scheme.block 0 true=0 := rfl
@[simp] theorem block_one : scheme.block 1 true=1 := rfl
@[simp] theorem block_two : scheme.block 2 true=3 := rfl
@[simp] theorem start_zero : scheme.start 0 true=0 := rfl
@[simp] theorem start_one : scheme.start 1 true=2 := rfl
@[simp] theorem start_two : scheme.start 2 true=4 := rfl

@[simp] theorem count_two : scheme.innerCount (encoding.edge ⟨2,by decide⟩)=2 := by
  rw [scheme.innerCount_eq]
  change 2-(assignment (encoding.edge ⟨2,by decide⟩)).val=2
  rw [assignment_two]
  norm_num

@[simp] theorem count_one : scheme.innerCount (encoding.edge ⟨1,by decide⟩)=1 := by
  rw [scheme.innerCount_eq]
  change 2-(assignment (encoding.edge ⟨1,by decide⟩)).val=1
  rw [assignment_one]
  norm_num

@[simp] theorem vacancy_two : scheme.vacancy (encoding.edge ⟨2,by decide⟩)=4 := by
  change NestedPacket.innerOrder (![3,2,2] : Fin 3 → ℕ)
    (assignment (encoding.edge ⟨2,by decide⟩)).castSucc=4
  rw [assignment_two]
  decide

@[simp] theorem vacancy_one : scheme.vacancy (encoding.edge ⟨1,by decide⟩)=2 := by
  change NestedPacket.innerOrder (![3,2,2] : Fin 3 → ℕ)
    (assignment (encoding.edge ⟨1,by decide⟩)).castSucc=2
  rw [assignment_one]
  decide

@[simp] theorem shift_two (a : ℕ) :
    (scheme.grow a).toScheme.shift 2 (by decide)=(a:ℤ) := by
  rw [scheme.grow_shift]
  have hs : scheme.toScheme.shift 2 (by decide)=0 := by
    change (scheme.start 0 true:ℤ)-scheme.start 2 true+
      (scheme.vacancy (encoding.edge ⟨2,by decide⟩):ℤ)=0
    rw [start_zero,start_two,vacancy_two]
    norm_num
  have hg : scheme.growthSlope 2 (by decide)=1 := by
    change (scheme.block 0 true:ℤ)-scheme.block 2 true+
      ((2*scheme.innerCount (encoding.edge ⟨2,by decide⟩):ℕ):ℤ)=1
    rw [block_zero,block_two,count_two]
    norm_num
  rw [hs,hg]
  ring

@[simp] theorem shift_one (a : ℕ) :
    (scheme.grow a).toScheme.shift 1 (by decide)=0 := by
  rw [scheme.grow_shift]
  have hs : scheme.toScheme.shift 1 (by decide)=0 := by
    change (scheme.start 2 true:ℤ)-scheme.start 1 true-
      (scheme.vacancy (encoding.edge ⟨1,by decide⟩):ℤ)=0
    rw [start_two,start_one,vacancy_one]
    norm_num
  have hg : scheme.growthSlope 1 (by decide)=0 := by
    change (scheme.block 2 true:ℤ)-scheme.block 1 true-
      ((2*scheme.innerCount (encoding.edge ⟨1,by decide⟩):ℕ):ℤ)=0
    rw [block_two,block_one,count_one]
    norm_num
  rw [hs,hg]
  ring

/-- Root 0 forces coordinates (A,C,B)=(0,a,a), with packet orders
(2a+3,2a+2,2a+2). This is the source example with its parameter shifted by 1. -/
theorem coordinates (a : ℕ) :
    (scheme.grow a).toScheme.coordinate 0 0=0 ∧
    (scheme.grow a).toScheme.coordinate 0 1=(a:ℤ) ∧
    (scheme.grow a).toScheme.coordinate 0 2=(a:ℤ) := by
  have h0 := (scheme.grow a).toScheme.coordinate_root 0
  have h2 := (scheme.grow a).toScheme.coordinate_child 0 2 (by decide)
  have h1 := (scheme.grow a).toScheme.coordinate_child 0 1 (by decide)
  change (scheme.grow a).toScheme.coordinate 0 2=
    physicalTransmission _ true true ((scheme.grow a).toScheme.coordinate 0 0)+_ at h2
  rw [physicalTransmission_identity,h0,shift_two,zero_add] at h2
  change (scheme.grow a).toScheme.coordinate 0 1=
    physicalTransmission _ true true ((scheme.grow a).toScheme.coordinate 0 2)+_ at h1
  rw [physicalTransmission_identity,h2,shift_one,add_zero] at h1
  exact ⟨h0,h1,h2⟩

/-- Actual complete alpha path states and both literal bridge lengths exist
for every parameter. The middle packet uses the same endpoint twice. -/
theorem feasible (a : ℕ) : (scheme.grow a).Feasible 0 := by
  apply ((scheme.grow a).feasible_iff 0).mpr
  intro i
  obtain ⟨h0,h1,h2⟩ := coordinates a
  fin_cases i
  · change IntEndpointAllowed (2*a+3) ((scheme.grow a).toScheme.coordinate 0 0)
    rw [h0]
    unfold IntEndpointAllowed
    omega
  · change IntEndpointAllowed (2*a+2) ((scheme.grow a).toScheme.coordinate 0 1)
    rw [h1]
    unfold IntEndpointAllowed
    omega
  · change IntEndpointAllowed (2*a+2) ((scheme.grow a).toScheme.coordinate 0 2)
    rw [h2]
    unfold IntEndpointAllowed
    omega

/-- The actual nested ranks are exactly 0, 4(a+1), 2(a+1) at A, B, C. -/
theorem actual_ranks (a : ℕ) : ∃ F : (scheme.grow a).States,
    (scheme.grow a).Realizes 0 F ∧
    (scheme.grow a).portRank F 0 true=0 ∧
    (scheme.grow a).portRank F 2 true=4*(a+1) ∧
    (scheme.grow a).portRank F 1 true=2*(a+1) := by
  obtain ⟨F,hF⟩ := feasible a
  have hs := ((scheme.grow a).realizes_iff 0 F).mp hF
  have h0 := (scheme.grow a).toScheme.realizes_coordinate hs 0
  have h2 := (scheme.grow a).toScheme.realizes_coordinate hs 2
  have h1 := (scheme.grow a).toScheme.realizes_coordinate hs 1
  rw [(coordinates a).1] at h0
  rw [(coordinates a).2.2] at h2
  rw [(coordinates a).2.1] at h1
  have hc0 : (F 0).coord true=0 := by exact_mod_cast h0
  have hc2 : (F 2).coord true=a := by exact_mod_cast h2
  have hc1 : (F 1).coord true=a := by exact_mod_cast h1
  refine ⟨F,hF,?_⟩
  simp only [NestedPathScheme.portRank_eq,NestedPathScheme.grow_start,
    block_zero,block_two,block_one,start_zero,start_two,start_one,hc0,hc2,hc1]
  constructor
  · omega
  · constructor <;> ring

theorem graceful (a : ℕ) :
    Graceful (graph quotient (fun i => Fin ((scheme.grow a).order i))
      (fun i => SimpleGraph.pathGraph ((scheme.grow a).order i)) (scheme.grow a).ports) :=
  (scheme.grow a).graceful_of_feasible (feasible a)

/-- The usual half-even-block numbers are extracted from the literal pairs,
rather than chosen independently of the physical layout. -/
theorem packet_numbers : evenPacketNumber 2 0=0 ∧ evenPacketNumber 2 2=1 ∧
    evenPacketNumber 2 1=2 := by
  have aux (i j : Fin 3) (he : foldedDepth i=j) : evenPacketNumber 2 j=i := by
    change (foldedDepthEquiv 2).symm j=i
    rw [← he]
    exact (foldedDepthEquiv 2).symm_apply_apply i
  exact ⟨aux 0 0 (by decide),aux 1 2 (by decide),aux 2 1 (by decide)⟩

theorem repeated_quotient_difference :
    edgeLength (fun i => (evenPacketNumber 2 i).val) (encoding.edge ⟨2,by decide⟩).val=1 ∧
    edgeLength (fun i => (evenPacketNumber 2 i).val) (encoding.edge ⟨1,by decide⟩).val=1 := by
  obtain ⟨h0,h2,h1⟩ := packet_numbers
  change Nat.dist (evenPacketNumber 2 0).val (evenPacketNumber 2 2).val=1 ∧
    Nat.dist (evenPacketNumber 2 2).val (evenPacketNumber 2 1).val=1
  rw [h0,h2,h1]
  decide

/-- The realized boundary construction does not arise from a graceful quotient
labeling in the even-block order, although its quotient shape is a path. -/
theorem usual_quotient_order_not_graceful :
    ¬∃ g : GracefulLabeling quotient 2,g.label=evenPacketNumber 2 := by
  rintro ⟨g,hg⟩
  have he := repeated_quotient_difference
  have h2 := g.edge_length (encoding.edge ⟨2,by decide⟩)
  have h1 := g.edge_length (encoding.edge ⟨1,by decide⟩)
  rw [hg,he.1] at h2
  rw [hg,he.2] at h1
  have hc : g.colors (encoding.edge ⟨2,by decide⟩)=g.colors (encoding.edge ⟨1,by decide⟩) :=
    Fin.ext (by omega)
  have hh := encoding.edge_injective (g.colors.injective hc)
  have := congrArg (fun x : {i : Fin 3 // i≠0} => x.val.val) hh
  norm_num at this

end ExactPath.QuotientPacket.BoundaryExample
