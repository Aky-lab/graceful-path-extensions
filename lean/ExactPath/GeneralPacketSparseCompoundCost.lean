import ExactPath.GeneralPacketSparseCompoundEngine
import ExactPath.GeneralPacketSparseCompoundGeometry
import ExactPath.GeneralPacketCorrectedPathCost

namespace ExactPath.QuotientPacket
open scoped BigOperators
open ComparablePacketGeometry SparseSizeCorrection
universe u
variable {h : ℕ} {V : Fin (h+1) → Type u} {G : ∀ i,SimpleGraph (V i)}
  {m : Fin (h+1) → ℕ} (seed : ∀ i,AlphaLabeling (G i) (m i)) (r : ∀ i,V i)

 theorem sparseCompound_class_bound (i : Fin (h+1)) (v : V i) :
    (seed i).classSize v≤m i+1 := by
  have := (seed i).cut_le
  unfold AlphaLabeling.classSize
  split_ifs <;> omega

 theorem sparseCompound_widths (t : Fin (h+1) → ℕ) (bits : Fin (h+1) → Bool) (i : Fin (h+1)) :
    sparseCompoundA seed r t bits i=
      (if lowForBit i (bits i) then (seed i).classSize (r i) else m i+1-(seed i).classSize (r i))+t i ∧
    sparseCompoundB seed r t bits i=
      (if lowForBit i (bits i) then m i+1-(seed i).classSize (r i) else (seed i).classSize (r i))+t i := by
  have := sparseCompound_class_bound seed i (r i)
  simp only [sparseCompoundB,sparseCompoundA,compoundCut]
  split_ifs <;> constructor <;> omega

 theorem sparseCompound_bands_change (t₀ t : Fin (h+1) → ℕ) (c : ℕ → ℤ)
    (ht : ∀ i,(t i:ℤ)=t₀ i+widthChange c i.val) (bits : Fin (h+1) → Bool) :
    (∀ i,(sparseCompoundA seed r t bits i:ℤ)=sparseCompoundA seed r t₀ bits i+widthChange c i.val) ∧
    (∀ i,(sparseCompoundB seed r t bits i:ℤ)=sparseCompoundB seed r t₀ bits i+widthChange c i.val) := by
  constructor <;> intro i
  · rw [(sparseCompound_widths seed r t bits i).1,(sparseCompound_widths seed r t₀ bits i).1]
    push_cast
    rw [ht i]
    ring
  · rw [(sparseCompound_widths seed r t bits i).2,(sparseCompound_widths seed r t₀ bits i).2]
    push_cast
    rw [ht i]
    ring

 theorem sparseCompound_block_cost {Q : SimpleGraph (Fin (h+1))}
    (g : GracefulLabeling Q h) (hd : ∀ i,depth g i=i) (bits : Fin (h+1) → Bool)
    (c : ℕ → ℤ) (i : Fin (h+1)) (p : CompoundPort (V i)) :
    |blockStartChange c (h+1) (sparseCompoundBlock seed r bits i p)|+|widthChange c i.val|≤
      (correctionVertexWeightNat g c i:ℤ) := by
  have he := abs_nonneg (blockStartChange c (h+1) (evenBlock g i).val)
  have ho := abs_nonneg (blockStartChange c (h+1) (oddBlock g i).val)
  rw [cast_correctionVertexWeightNat]
  unfold correctionVertexWeight
  rw [hd i]
  unfold sparseCompoundBlock
  rw [compoundBand_lowForBit,blockAt_lowForBit g hd]
  cases compoundBand (seed i) (r i) (bits i) p <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

 theorem sparseCompound_width_perturbation (t₀ t : Fin (h+1) → ℕ) (c : ℕ → ℤ)
    (ht : ∀ i,(t i:ℤ)=t₀ i+widthChange c i.val) (W D : ℕ)
    (hw : ∀ i p,W≤compoundWidth (seed i) (r i) (t₀ i) p ∧
      compoundWidth (seed i) (r i) (t₀ i) p≤W+D)
    (i j : Fin (h+1)) (p : CompoundPort (V i)) (q : CompoundPort (V j)) :
    |(compoundWidth (seed i) (r i) (t i) p:ℤ)-compoundWidth (seed j) (r j) (t j) q|≤
      D+|widthChange c i.val|+|widthChange c j.val| := by
  have hi := hw i p
  have hj := hw j q
  have hti := ht i
  have htj := ht j
  have h1 := le_abs_self (widthChange c i.val)
  have h2 := neg_abs_le (widthChange c i.val)
  have h3 := le_abs_self (widthChange c j.val)
  have h4 := neg_abs_le (widthChange c j.val)
  rw [abs_le]
  cases p <;> cases q <;> dsimp [compoundWidth] at * <;> constructor <;> omega

 theorem sparseCompound_drift {Q : SimpleGraph (Fin (h+1))}
    (g : GracefulLabeling Q h) (hd : ∀ i,depth g i=i) {root : Fin (h+1)}
    (E : RootedEdgeEncoding Q root) (t₀ t : Fin (h+1) → ℕ) (c : ℕ → ℤ)
    (h0 : c 0=0) (hend : c (h+1)=0)
    (ht : ∀ i,(t i:ℤ)=t₀ i+widthChange c i.val) (W C : ℕ)
    (bits : Fin (h+1) → Bool)
    (ha : ∀ i,W≤sparseCompoundA seed r t₀ bits i ∧ sparseCompoundA seed r t₀ bits i≤W+2*(C+1))
    (hb : ∀ i,W≤sparseCompoundB seed r t₀ bits i ∧ sparseCompoundB seed r t₀ bits i≤W+2*(C+1))
    (hw : ∀ i p,W≤compoundWidth (seed i) (r i) (t₀ i) p ∧
      compoundWidth (seed i) (r i) (t₀ i) p≤W+2*(C+1))
    (exitPort : ∀ i,i≠root → CompoundPort (V (E.parent i)))
    (hbits : ∀ i (hi : i≠root),bits i=compoundBand (seed (E.parent i)) (r (E.parent i))
      (bits (E.parent i)) (exitPort i hi)) (i : Fin (h+1)) (hi : i≠root) (x : ℤ) :
    |trial x (sparseCompoundStart seed r t bits (E.parent i) (exitPort i hi))
      (sparseCompoundStart seed r t bits i (.inl ()))
      (vacancy (a:=sparseCompoundA seed r t bits) (b:=sparseCompoundB seed r t bits) g (E.edge ⟨i,hi⟩))
      (decide (sparseCompoundBlock seed r bits (E.parent i) (exitPort i hi)≤
        sparseCompoundBlock seed r bits i (.inl ())))-x|+
      |(compoundWidth (seed i) (r i) (t i) (.inl ()) : ℤ)-
        compoundWidth (seed (E.parent i)) (r (E.parent i)) (t (E.parent i)) (exitPort i hi)|≤
      correctedEdgeCost g E c ⟨i,hi⟩+(4*(h+1)+2)*C := by
  let u := sparseCompoundBlock seed r bits (E.parent i) (exitPort i hi)
  let v := sparseCompoundBlock seed r bits i (.inl ())
  have hu : u<2*(h+1) := blockAt_lt _ _
  have hv : v<2*(h+1) := blockAt_lt _ _
  have hdist : Nat.dist u v=2*((g.colors (E.edge ⟨i,hi⟩)).val+1) := by
    dsimp [u,v,sparseCompoundBlock]
    rw [compoundBand_lowForBit,← hbits i hi]
    change Nat.dist (blockAt (E.parent i) (lowForBit (E.parent i) (bits i)))
      (blockAt i (lowForBit i (bits i)))=_
    rw [same_bit_block_distance g hd]
    have he := g.edge_length (E.edge ⟨i,hi⟩)
    change Nat.dist (g.label (E.parent i)).val (g.label i).val=_ at he
    rw [he]
  obtain ⟨hca,hcb⟩ := sparseCompound_bands_change seed r t₀ t c ht bits
  have hbnd := sparse_compound_corrected_trial_bound g
    (sparseCompoundA seed r t₀ bits) (sparseCompoundB seed r t₀ bits)
    (sparseCompoundA seed r t bits) (sparseCompoundB seed r t bits)
    c h0 hend hca hcb W (2*(C+1)) u v ha hb hu hv (E.edge ⟨i,hi⟩) hdist x
  have hwbd := sparseCompound_width_perturbation seed r t₀ t c ht W (2*(C+1)) hw
    i (E.parent i) (.inl ()) (exitPort i hi)
  have hpu := sparseCompound_block_cost seed r g hd bits c (E.parent i) (exitPort i hi)
  have hpv := sparseCompound_block_cost seed r g hd bits c i (.inl ())
  change |blockStartChange c (h+1) u|+_≤_ at hpu
  change |blockStartChange c (h+1) v|+_≤_ at hpv
  change |trial x _ _ _ _-x|+_≤_
  change |trial x (sparseCompoundStart seed r t bits (E.parent i) (exitPort i hi))
    (sparseCompoundStart seed r t bits i (.inl ())) _ _-x|≤_ at hbnd
  unfold correctedEdgeCost
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Int.natCast_natAbs]
  push_cast at hbnd hwbd
  dsimp only [u,v] at hbnd hpu hpv
  norm_num only at *
  nlinarith

end ExactPath.QuotientPacket
