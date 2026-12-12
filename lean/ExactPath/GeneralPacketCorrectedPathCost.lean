import ExactPath.GeneralPacketPathLayout
import ExactPath.ComparablePacketDrift
import ExactPath.ComparablePacketIncidence

namespace ExactPath.QuotientPacket
open scoped BigOperators
open SparseSizeCorrection

variable {h : ℕ} {Q : SimpleGraph (Fin (h+1))} (g : GracefulLabeling Q h)

/-- A bit-independent correction weight; both complementary starts are charged.
Degree bounds can therefore control its actual edge incidences. -/
noncomputable abbrev correctedVertexWeight (c : ℕ → ℤ) (i : Fin (h+1)) : ℕ :=
  ComparablePacketGeometry.correctionVertexWeightNat g c i

variable {root : Fin (h+1)} (E : RootedEdgeEncoding Q root)

noncomputable abbrev correctedBridgeCost (c : ℕ → ℤ) (i : Fin (h+1)) (hi : i≠root) : ℕ :=
  ComparablePacketGeometry.correctedEdgeCost g E c ⟨i,hi⟩

noncomputable def correctedPathCost (c : ℕ → ℤ) (i : Fin (h+1)) : ℕ :=
  if hi : i=root then 0 else correctedBridgeCost g E c i hi

@[simp] theorem correctedPathCost_root (c : ℕ → ℤ) : correctedPathCost g E c root=0 := by
  simp [correctedPathCost]

 theorem correctedPathCost_child (c : ℕ → ℤ) (i : Fin (h+1)) (hi : i≠root) :
    correctedPathCost g E c i=correctedBridgeCost g E c i hi := by
  simp [correctedPathCost,hi]

 theorem sum_correctedPathCost (c : ℕ → ℤ) :
    (∑ i,correctedPathCost g E c i)=
      ∑ v : {i : Fin (h+1) // i≠root},ComparablePacketGeometry.correctedEdgeCost g E c v := by
  classical
  have hh := Fintype.sum_subtype_add_sum_subtype (fun i : Fin (h+1) => i≠root)
    (correctedPathCost g E c)
  have hz : (∑ v : {i : Fin (h+1) // ¬i≠root},correctedPathCost g E c v.val)=0 := by
    apply Finset.sum_eq_zero
    intro v hv
    have he : v.val=root := by simpa using v.property
    rw [he,correctedPathCost_root]
  have hc : (∑ v : {i : Fin (h+1) // i≠root},correctedPathCost g E c v.val)=
      ∑ v : {i : Fin (h+1) // i≠root},ComparablePacketGeometry.correctedEdgeCost g E c v := by
    apply Finset.sum_congr rfl
    intro v hv
    exact correctedPathCost_child g E c v.val v.property
  rw [hz,hc,add_zero] at hh
  exact hh.symm

 theorem correctedVertexWeight_bounds (hdepth : ∀ i,depth g i=i)
    (k : Fin (h+1) → ℕ) (bits : Fin (h+1) → Bool) (c : ℕ → ℤ)
    (i : Fin (h+1)) (p : Bool) :
    |blockStartChange c (h+1) (pathBlock k bits i p)|+|widthChange c i.val|≤
      correctedVertexWeight g c i := by
  have he := abs_nonneg (blockStartChange c (h+1) (evenBlock g i).val)
  have ho := abs_nonneg (blockStartChange c (h+1) (oddBlock g i).val)
  change _≤(ComparablePacketGeometry.correctionVertexWeightNat g c i : ℤ)
  rw [ComparablePacketGeometry.cast_correctionVertexWeightNat]
  unfold ComparablePacketGeometry.correctionVertexWeight
  rw [hdepth i]
  rcases pathBlock_choice g k bits hdepth i p with hp | hp <;> rw [hp] <;> omega

/-- Near-balanced actual path bands determine their floor and ceiling widths. -/
theorem path_halves_of_bands (l u : ℕ) (hlo : l≤u) (hhi : u≤l+1) :
    (l+u)/2=l ∧ (l+u+1)/2=u := by omega

/-- The physical orientation is selected by the internally chosen bit; it is
not an independent width-placement oracle. -/
def orientLow (l u : Fin (h+1) → ℕ) (bits : Fin (h+1) → Bool) (i : Fin (h+1)) : ℕ :=
  if lowForBit i (bits i) then u i else l i

def orientHigh (l u : Fin (h+1) → ℕ) (bits : Fin (h+1) → Bool) (i : Fin (h+1)) : ℕ :=
  if lowForBit i (bits i) then l i else u i

 theorem pathLowWidth_of_bands (l u : Fin (h+1) → ℕ) (bits : Fin (h+1) → Bool)
    (hlo : ∀ i,l i≤u i) (hhi : ∀ i,u i≤l i+1) :
    pathLowWidth (fun i => l i+u i) bits=orientLow l u bits := by
  funext i
  have hh := path_halves_of_bands (l i) (u i) (hlo i) (hhi i)
  simp only [pathLowWidth,orientLow,hh.1,hh.2]

 theorem pathHighWidth_of_bands (l u : Fin (h+1) → ℕ) (bits : Fin (h+1) → Bool)
    (hlo : ∀ i,l i≤u i) (hhi : ∀ i,u i≤l i+1) :
    pathHighWidth (fun i => l i+u i) bits=orientHigh l u bits := by
  funext i
  have hh := path_halves_of_bands (l i) (u i) (hlo i) (hhi i)
  simp only [pathHighWidth,orientHigh,hh.1,hh.2]

/-- Exact corrected drift charged only to the actual parent/child packets and
actual quotient vacancy. Both bit-dependent start choices are bounded by the
same explicit, bit-independent edge cost. -/
theorem corrected_path_cost_bound
    (hdepth : ∀ i,depth g i=i)
    (l₀ u₀ l u : Fin (h+1) → ℕ) (hlo : ∀ i,l i≤u i) (hhi : ∀ i,u i≤l i+1)
    (c : ℕ → ℤ) (h0 : c 0=0) (hend : c (h+1)=0)
    (hl : ∀ i,(l i : ℤ)=l₀ i+widthChange c i.val)
    (hu : ∀ i,(u i : ℤ)=u₀ i+widthChange c i.val)
    (W : ℕ) (hWl : ∀ i,W≤l₀ i ∧ l₀ i≤W+2) (hWu : ∀ i,W≤u₀ i ∧ u₀ i≤W+2)
    (entry exitPort : ∀ i,i≠root → Bool) (bits : Fin (h+1) → Bool)
    (hbits : ∀ i (hi : i≠root),tipBand (l i+u i) (bits i) (entry i hi)=
      tipBand (l (E.parent i)+u (E.parent i)) (bits (E.parent i)) (exitPort i hi))
    (i : Fin (h+1)) (hi : i≠root) (t : ℤ) :
    |pathTrial g E (fun i => l i+u i) bits entry exitPort i hi t-t|+
      |(((l i+u i+1)/2 : ℕ) : ℤ)-((l (E.parent i)+u (E.parent i)+1)/2 : ℕ)|≤
        correctedPathCost g E c i := by
  let k := fun i => l i+u i
  let a₀ := orientLow l₀ u₀ bits
  let b₀ := orientHigh l₀ u₀ bits
  let a := pathLowWidth k bits
  let b := pathHighWidth k bits
  have ha (j : Fin (h+1)) : (a j : ℤ)=a₀ j+widthChange c j.val := by
    have he := pathLowWidth_of_bands l u bits hlo hhi
    change ((pathLowWidth (fun i => l i+u i) bits) j : ℤ)=_
    rw [he]
    dsimp [orientLow,a₀]
    split_ifs <;> first | exact hu j | exact hl j
  have hb (j : Fin (h+1)) : (b j : ℤ)=b₀ j+widthChange c j.val := by
    have he := pathHighWidth_of_bands l u bits hlo hhi
    change ((pathHighWidth (fun i => l i+u i) bits) j : ℤ)=_
    rw [he]
    dsimp [orientHigh,b₀]
    split_ifs <;> first | exact hl j | exact hu j
  have hWa (j : Fin (h+1)) : W≤a₀ j ∧ a₀ j≤W+2 := by
    dsimp [a₀,orientLow]; split_ifs <;> first | exact hWu j | exact hWl j
  have hWb (j : Fin (h+1)) : W≤b₀ j ∧ b₀ j≤W+2 := by
    dsimp [b₀,orientHigh]; split_ifs <;> first | exact hWl j | exact hWu j
  let x := pathBlock k bits (E.parent i) (exitPort i hi)
  let y := pathBlock k bits i (entry i hi)
  have hx : x<2*(h+1) := blockAt_lt _ _
  have hy : y<2*(h+1) := blockAt_lt _ _
  have hd := pathBlock_edge_distance g E k bits entry exitPort hdepth hbits i hi
  have ht := ComparablePacketGeometry.corrected_trial_bound g a₀ b₀ a b c h0 hend ha hb
    W x y hWa hWb hx hy (E.edge ⟨i,hi⟩) hd t
  have hw := ComparablePacketGeometry.width_perturbation (u₀ i) (u₀ (E.parent i))
    (u i) (u (E.parent i)) W (widthChange c i.val) (widthChange c (E.parent i).val)
    (hu i) (hu (E.parent i)) (hWu i) (hWu (E.parent i))
  have hp := correctedVertexWeight_bounds g hdepth k bits c (E.parent i) (exitPort i hi)
  have hc := correctedVertexWeight_bounds g hdepth k bits c i (entry i hi)
  have hiu := (path_halves_of_bands (l i) (u i) (hlo i) (hhi i)).2
  have hpu := (path_halves_of_bands (l (E.parent i)) (u (E.parent i)) (hlo _) (hhi _)).2
  rw [hiu,hpu,correctedPathCost_child g E c i hi]
  change |pathTrial g E k bits entry exitPort i hi t-t|+_≤_
  change |pathTrial g E k bits entry exitPort i hi t-t|≤_ at ht
  change |blockStartChange c (h+1) x|+|widthChange c (E.parent i).val|≤_ at hp
  change |blockStartChange c (h+1) y|+|widthChange c i.val|≤_ at hc
  dsimp only [correctedVertexWeight] at hp hc
  simp only [correctedBridgeCost,ComparablePacketGeometry.correctedEdgeCost,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Int.natCast_natAbs]
  omega

end ExactPath.QuotientPacket
