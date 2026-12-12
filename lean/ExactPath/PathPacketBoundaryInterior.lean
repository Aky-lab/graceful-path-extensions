import ExactPath.PathPacketBoundaryNested

set_option maxHeartbeats 600000

namespace ExactPath.QuotientPacket

/-- Strict interior margins force the two within-band coordinates to differ
by less than one base width minus the entire correction budget. -/
theorem interior_coordinate_difference (n A D wp wq : ℕ) (t u : ℤ)
    (hp : wp≤A+D) (hq : wq≤A+D)
    (ht : ((2*n+1)*D:ℕ)<2*margin wp t)
    (hu : ((2*n+1)*D:ℕ)<2*margin wq u) :
    |t-u|+(2*n*D:ℕ)<A := by
  have ht₁ := min_le_left t ((wp:ℤ)-1-t)
  have ht₂ := min_le_right t ((wp:ℤ)-1-t)
  have hu₁ := min_le_left u ((wq:ℤ)-1-u)
  have hu₂ := min_le_right u ((wq:ℤ)-1-u)
  dsimp only [margin] at ht hu
  have hp' : (wp:ℤ)≤(A:ℤ)+D := by exact_mod_cast hp
  have hq' : (wq:ℤ)≤(A:ℤ)+D := by exact_mod_cast hq
  push_cast at ht hu ⊢
  rcases le_total 0 (t-u) with hh | hh
  · rw [abs_of_nonneg hh]
    nlinarith only [ht,hu,hp',hq',ht₁,ht₂,hu₁,hu₂]
  · rw [abs_of_nonpos hh]
    nlinarith only [ht,hu,hp',hq',ht₁,ht₂,hu₁,hu₂]

/-- An integer multiple strictly smaller than one positive unit must vanish. -/
theorem multiple_small_eq_zero (m A : ℤ) (hA : 0<A) (h : |m*A|<A) : m=0 := by
  rw [abs_lt] at h
  rcases lt_trichotomy m 0 with hm | hm | hm
  · have : m≤ -1 := by omega
    nlinarith [h.1]
  · exact hm
  · have : 1≤m := by omega
    nlinarith [h.2]

/-- Prefix and vacancy corrections cannot repair an incorrect equal-width
block distance when both ports satisfy the source's strict interior bound. -/
theorem interior_bridge_block_distance
    (n A D i j d E F P wp wq : ℕ) (t u : ℤ)
    (hij : i<j) (hjn : j≤2*n) (hdn : d≤n)
    (hp : wp≤A+D) (hq : wq≤A+D)
    (ht : ((2*n+1)*D:ℕ)<2*margin wp t)
    (hu : ((2*n+1)*D:ℕ)<2*margin wq u)
    (hstart : ((j-i)*A:ℕ)≤F-E ∧ F-E≤(j-i)*(A+D))
    (hEF : E≤F)
    (hP : 2*d*A≤P ∧ P≤2*d*(A+D))
    (hbridge : (F:ℤ)+u-((E:ℤ)+t)=P) : j-i=2*d := by
  have hdiff := interior_coordinate_difference n A D wp wq t u hp hq ht hu
  have hA : 0<(A:ℤ) := lt_of_le_of_lt (by positivity) hdiff
  have hcast : ((F-E:ℕ):ℤ)=(F:ℤ)-E := by omega
  have hj : j-i≤2*n := by omega
  have he := hstart
  have hv := hP
  zify at he hv hj hdn
  rw [hcast] at he
  push_cast at he hv hj hdn hdiff
  let c : ℤ := (F:ℤ)-E-((j:ℤ)-i)*A
  let v : ℤ := (P:ℤ)-2*d*A
  have hc : 0≤c ∧ c≤2*n*D := by
    have hi' : ((j-i:ℕ):ℤ)=(j:ℤ)-i := by omega
    rw [hi'] at he
    dsimp [c]
    have hbound := mul_le_mul_of_nonneg_right hj (show (0:ℤ)≤D by positivity)
    rw [hi'] at hbound
    constructor <;> nlinarith only [he.1,he.2,hbound]
  have hv' : 0≤v ∧ v≤2*n*D := by
    dsimp [v]
    have hbound := mul_le_mul_of_nonneg_right hdn (show (0:ℤ)≤D by positivity)
    constructor <;> nlinarith only [hv.1,hv.2,hbound]
  have heq : ((j:ℤ)-i-2*d)*A=t-u+v-c := by dsimp [c,v]; linear_combination hbridge
  have hab : |((j:ℤ)-i-2*d)*A|<(A:ℤ) := by
    rw [heq]
    calc
      |t-u+v-c|=|(t-u)+(v-c)| := by congr 1; ring
      _≤|t-u|+|v-c| := abs_add_le _ _
      _≤|t-u|+2*n*D := by
        have hh : |v-c|≤2*n*D := by rw [abs_le]; constructor <;> omega
        exact add_le_add (le_refl _) hh
      _<A := hdiff
  have hz := multiple_small_eq_zero ((j:ℤ)-i-2*d) A hA hab
  omega

/-- The needed start estimate is a theorem of the actual physical block list,
not an assumed approximation of its prefix positions. -/
theorem interior_physical_prefix_distance
    (l : List ℕ) (n A D i j d P wp wq : ℕ) (t u : ℤ)
    (hlen : l.length=2*n) (hw : ∀ w∈l,A≤w ∧ w≤A+D)
    (hij : i<j) (hjn : j≤2*n) (hdn : d≤n)
    (hp : wp≤A+D) (hq : wq≤A+D)
    (ht : ((2*n+1)*D:ℕ)<2*margin wp t)
    (hu : ((2*n+1)*D:ℕ)<2*margin wq u)
    (hP : 2*d*A≤P ∧ P≤2*d*(A+D))
    (hbridge : ((l.take j).sum:ℤ)+u-(((l.take i).sum:ℤ)+t)=P) :
    j-i=2*d := by
  apply interior_bridge_block_distance n A D i j d (l.take i).sum (l.take j).sum
    P wp wq t u hij hjn hdn hp hq ht hu
  · exact prefix_interval_bounds l A D i j hw hij.le (by omega)
  · exact prefix_sum_mono l hij.le
  · exact hP
  · exact hbridge

/-- The packet numbering extracted from the even member of each complementary
block pair, without assuming a graceful quotient labeling. -/
noncomputable def evenPacketNumber (h : ℕ) : Fin (h+1) ≃ Fin (h+1) :=
  (foldedDepthEquiv h).symm

theorem blockAt_evenPacketNumber {h : ℕ} (i : Fin (h+1)) (p : Bool) :
    blockAt i p=2*(evenPacketNumber h i).val ∨
      blockAt i p=2*h+1-2*(evenPacketNumber h i).val := by
  let k := evenPacketNumber h i
  have hk := k.isLt
  have he : foldedDepth k=i := (foldedDepthEquiv h).apply_symm_apply i
  have hh := foldedDepth_position k
  rw [he] at hh
  change i.val=min (2*k.val) (2*h+1-2*k.val) at hh
  change blockAt i p=2*k.val ∨ blockAt i p=2*h+1-2*k.val
  cases p <;> simp only [blockAt,if_true,Bool.false_eq_true,if_false] <;> omega

/-- Even block separation yields exactly the distance in the extracted
packet numbering. Opposite-parity band choices are ruled out automatically. -/
theorem even_block_distance_packet_number {h : ℕ} (i j : Fin (h+1))
    (p q : Bool) (d : ℕ) (hd : Nat.dist (blockAt i p) (blockAt j q)=2*d) :
    Nat.dist (evenPacketNumber h i).val (evenPacketNumber h j).val=d := by
  have hi := (evenPacketNumber h i).isLt
  have hj := (evenPacketNumber h j).isLt
  rcases blockAt_evenPacketNumber i p with hp | hp <;>
    rcases blockAt_evenPacketNumber j q with hq | hq <;>
    rw [hp,hq] at hd <;> unfold Nat.dist at hd ⊢ <;> omega

namespace NestedPathScheme
variable {h : ℕ} {Q : SimpleGraph (Fin (h+1))} {r : Fin (h+1)}
  {E : RootedEdgeEncoding Q r} (S : NestedPathScheme E)

theorem innerCount_eq (e : Q.edgeSet) : S.innerCount e=h-(S.assignment e).val := by
  unfold innerCount
  have hh : Finset.univ.filter (fun j : Fin (h+1) => (S.assignment e).castSucc<j)=
      Finset.Ioi (S.assignment e).castSucc := by ext j; simp
  rw [hh,Fin.card_Ioi]
  simp

/-- Once the strict-interior argument supplies each physical block distance,
the quotient graceful labeling is constructed, rather than postulated. -/
noncomputable def quotientGracefulOfBlockDistances
    (hd : ∀ i (hi : i≠r),
      Nat.dist (S.block (E.parent i) (S.exitPort i hi)) (S.block i (S.entry i))=
        2*S.innerCount (E.edge ⟨i,hi⟩)) : GracefulLabeling Q h where
  label := evenPacketNumber h
  colors := S.assignment.trans Fin.revPerm
  edge_length e := by
    obtain ⟨⟨i,hi⟩,rfl⟩ := E.edge_surjective e
    change Nat.dist (evenPacketNumber h (E.parent i)).val (evenPacketNumber h i).val=
      (Fin.revPerm (S.assignment (E.edge ⟨i,hi⟩))).val+1
    have hh := even_block_distance_packet_number (E.parent i) i
      (tipBand (S.order (E.parent i)) (S.firstLow (E.parent i)) (S.exitPort i hi))
      (tipBand (S.order i) (S.firstLow i) (S.entry i))
      (S.innerCount (E.edge ⟨i,hi⟩)) (hd i hi)
    rw [hh,S.innerCount_eq]
    have ht := (S.assignment (E.edge ⟨i,hi⟩)).isLt
    simp only [Fin.revPerm_apply,Fin.val_rev]
    omega

theorem vacancy_size_bounds (A D : ℕ)
    (hk : ∀ i,2*A≤S.order i ∧ S.order i≤2*(A+D)) (e : Q.edgeSet) :
    2*S.innerCount e*A≤S.vacancy e ∧ S.vacancy e≤2*S.innerCount e*(A+D) := by
  have hl := Finset.sum_le_sum (s := Finset.univ.filter
    (fun j : Fin (h+1) => (S.assignment e).castSucc<j))
    (f := fun _ => 2*A) (g := S.order) (fun i _ => (hk i).1)
  have hu := Finset.sum_le_sum (s := Finset.univ.filter
    (fun j : Fin (h+1) => (S.assignment e).castSucc<j))
    (f := S.order) (g := fun _ => 2*(A+D)) (fun i _ => (hk i).2)
  simp only [Finset.sum_const,nsmul_eq_mul] at hl hu
  norm_cast at hl hu
  dsimp [vacancy,NestedPacket.innerOrder,innerCount]
  constructor
  · nlinarith only [hl]
  · nlinarith only [hu]

/-- The source's interior condition forces the exact physical separation
at every actual realized bridge of the nested path-packet graph. -/
theorem interior_port_block_distance (F : S.States) (A D : ℕ)
    (ha : ∀ i,A≤S.lowWidth i ∧ S.lowWidth i≤A+D)
    (hb : ∀ i,A≤S.highWidth i ∧ S.highWidth i≤A+D)
    (i j : Fin (h+1)) (p q : Bool) (e : Q.edgeSet) (hne : i≠j)
    (ht : ((2*(h+1)+1)*D:ℕ)<2*margin ((S.order i+1)/2) ((F i).coord p))
    (hu : ((2*(h+1)+1)*D:ℕ)<2*margin ((S.order j+1)/2) ((F j).coord q))
    (hlength : Nat.dist (S.portRank F i p) (S.portRank F j q)=S.vacancy e) :
    Nat.dist (S.block i p) (S.block j q)=2*S.innerCount e := by
  have hne' : S.block i p≠S.block j q := fun he => hne (blockAt_packet_injective i j _ _ he)
  have hwidth (v : Fin (h+1)) : (S.order v+1)/2≤A+D := by
    have hl := (ha v).2
    have hh := (hb v).2
    dsimp [lowWidth,highWidth] at hl hh
    split_ifs at hl hh <;> omega
  have hk (v : Fin (h+1)) : 2*A≤S.order v ∧ S.order v≤2*(A+D) := by
    have hl := ha v
    have hh := hb v
    have he := S.width_sum v
    omega
  have hv := S.vacancy_size_bounds A D hk e
  have hd : S.innerCount e≤h+1 := by rw [S.innerCount_eq]; omega
  let l := NestedPacket.physicalWidths S.lowWidth S.highWidth
  have hlen : l.length=2*(h+1) := by simp [l,NestedPacket.physicalWidths]; omega
  have hwl : ∀ w∈l,A≤w ∧ w≤A+D := physicalWidths_bounds _ _ A D ha hb
  have hi : S.block i p<2*(h+1) := blockAt_lt _ _
  have hj : S.block j q<2*(h+1) := blockAt_lt _ _
  rcases lt_or_gt_of_ne hne' with hij | hij
  · have hr := S.portRank_lt F i j p q hij
    have heq : (S.start j q:ℤ)+(F j).coord q-
        ((S.start i p:ℤ)+(F i).coord p)=S.vacancy e := by
      rw [S.portRank_eq,S.portRank_eq] at hr hlength
      unfold Nat.dist at hlength
      omega
    have hh := interior_physical_prefix_distance l (h+1) A D
      (S.block i p) (S.block j q) (S.innerCount e) (S.vacancy e)
      ((S.order i+1)/2) ((S.order j+1)/2) ((F i).coord p) ((F j).coord q)
      hlen hwl hij hj.le hd (hwidth i) (hwidth j) ht hu hv heq
    unfold Nat.dist
    omega
  · have hr := S.portRank_lt F j i q p hij
    have heq : (S.start i p:ℤ)+(F i).coord p-
        ((S.start j q:ℤ)+(F j).coord q)=S.vacancy e := by
      rw [S.portRank_eq,S.portRank_eq] at hr hlength
      unfold Nat.dist at hlength
      omega
    have hh := interior_physical_prefix_distance l (h+1) A D
      (S.block j q) (S.block i p) (S.innerCount e) (S.vacancy e)
      ((S.order j+1)/2) ((S.order i+1)/2) ((F j).coord q) ((F i).coord p)
      hlen hwl hij hi.le hd (hwidth j) (hwidth i) hu ht hv heq
    unfold Nat.dist
    omega

/-- Interior necessity in graph form: any realization with all bridge ports
strictly inside the stated boundary layer forces a graceful quotient. -/
noncomputable def quotientGracefulOfInterior {R : ℤ} (F : S.States) (hF : S.Realizes R F)
    (A D : ℕ)
    (ha : ∀ i,A≤S.lowWidth i ∧ S.lowWidth i≤A+D)
    (hb : ∀ i,A≤S.highWidth i ∧ S.highWidth i≤A+D)
    (hm : ∀ i (hi : i≠r),
      ((2*(h+1)+1)*D:ℕ)<2*margin ((S.order (E.parent i)+1)/2)
        ((F (E.parent i)).coord (S.exitPort i hi)) ∧
      ((2*(h+1)+1)*D:ℕ)<2*margin ((S.order i+1)/2) ((F i).coord (S.entry i))) :
    GracefulLabeling Q h :=
  S.quotientGracefulOfBlockDistances (by
    intro i hi
    apply S.interior_port_block_distance F A D ha hb (E.parent i) i
      (S.exitPort i hi) (S.entry i) (E.edge ⟨i,hi⟩) (E.parent_ne hi)
      (hm i hi).1 (hm i hi).2
    have hh := hF.2 (E.edge ⟨i,hi⟩)
    simpa only [ports,rootedPorts_left,rootedPorts_right] using hh)

end NestedPathScheme

end ExactPath.QuotientPacket
