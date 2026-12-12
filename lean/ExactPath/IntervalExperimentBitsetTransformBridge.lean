import ExactPath.IntervalExperimentBitsetBridge
import ExactPath.IntervalExperimentBitsetColumns

namespace ExactPath.IntervalExperiment.Kernel
set_option maxHeartbeats 0

/-- The table covers every source bit used by an edge on at most16 ranks. -/
theorem columnMask_testBit {gap i : Nat} (hg : gap≤16) (hi : i<256) :
    (columnMask gap).testBit i=decide (i%16<gap) := by
  interval_cases gap
  all_goals first
    | exact columnMask_bits_0 ⟨i,hi⟩
    | exact columnMask_bits_1 ⟨i,hi⟩
    | exact columnMask_bits_2 ⟨i,hi⟩
    | exact columnMask_bits_3 ⟨i,hi⟩
    | exact columnMask_bits_4 ⟨i,hi⟩
    | exact columnMask_bits_5 ⟨i,hi⟩
    | exact columnMask_bits_6 ⟨i,hi⟩
    | exact columnMask_bits_7 ⟨i,hi⟩
    | exact columnMask_bits_8 ⟨i,hi⟩
    | exact columnMask_bits_9 ⟨i,hi⟩
    | exact columnMask_bits_10 ⟨i,hi⟩
    | exact columnMask_bits_11 ⟨i,hi⟩
    | exact columnMask_bits_12 ⟨i,hi⟩
    | exact columnMask_bits_13 ⟨i,hi⟩
    | exact columnMask_bits_14 ⟨i,hi⟩
    | exact columnMask_bits_15 ⟨i,hi⟩
    | exact columnMask_bits_16 ⟨i,hi⟩

theorem power_and (k bits : Nat) :
    (2^k &&& bits)=if bits.testBit k then 2^k else 0 := by
  rw [Nat.and_comm,Nat.and_two_pow]
  cases h : bits.testBit k <;> simp

theorem power_shift (i j : Nat) : (2^i) <<< j=2^(i+j) := by
  rw [Nat.shiftLeft_eq,Nat.pow_add]

theorem raisedMask_or (a b size gap : Nat) :
    raisedMask (a ||| b) size gap=raisedMask a size gap ||| raisedMask b size gap := by
  simp only [raisedMask,Nat.and_or_distrib_right,Nat.shiftLeft_or_distrib]
  ac_rfl

/-- Raising a single actual oriented edge agrees with the bitmap transform. -/
theorem raisedMask_edge {e : Edge} {gap : Nat} (hord : e.1<e.2) (hb : e.2<16)
    (hg : gap≤16) (size : Nat) :
    raisedMask (2^edgeIndex e) size gap=
      2^(edgeIndex (raiseRank size gap e.1,raiseRank size gap e.2)) := by
  have hi : edgeIndex e<256 := by unfold edgeIndex; omega
  have hc : (columnMask gap).testBit (edgeIndex e)=decide (e.2<gap) := by
    rw [columnMask_testBit hg hi]
    simp [edgeIndex,Nat.add_mod,Nat.mul_mod,Nat.mod_eq_of_lt hb]
  have hr : (rowMask gap).testBit (edgeIndex e)=decide (e.1<gap) := by
    exact (Nat.testBit_two_pow_sub_one (16*gap) (edgeIndex e)).trans (by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      unfold edgeIndex
      omega)
  have hf : fullMask.testBit (edgeIndex e)=true := by
    exact (Nat.testBit_two_pow_sub_one 256 (edgeIndex e)).trans (decide_eq_true_eq.mpr hi)
  by_cases hbg : e.2<gap
  · have hag : e.1<gap := by omega
    simp [raisedMask,power_and,hc,hr,hf,Nat.testBit_xor,hbg,hag,raiseRank,
      show ¬gap≤e.1 by omega,show ¬gap≤e.2 by omega]
  · by_cases hag : e.1<gap
    · simp only [raisedMask,power_and,hc,hr,hf,Nat.testBit_xor,hbg,hag,
        decide_true,decide_false,Bool.bne_true,Bool.bne_false,Bool.not_true,
        Bool.not_false,Bool.false_eq_true,↓reduceIte,Nat.zero_and,Nat.or_zero,
        Nat.zero_or,Nat.zero_shiftLeft]
      rw [power_shift]
      congr 1
      simp only [edgeIndex,raiseRank,show ¬gap≤e.1 by omega,show gap≤e.2 by omega,
        ↓reduceIte,Nat.add_zero]
      omega
    · simp only [raisedMask,power_and,hc,hr,hf,Nat.testBit_xor,hbg,hag,
        decide_true,decide_false,Bool.bne_true,Bool.bne_false,Bool.not_true,
        Bool.not_false,Bool.false_eq_true,↓reduceIte,Nat.zero_and,Nat.or_zero,
        Nat.zero_or,Nat.zero_shiftLeft]
      rw [power_shift]
      congr 1
      simp only [edgeIndex,raiseRank,show gap≤e.1 by omega,show gap≤e.2 by omega,
        ↓reduceIte]
      omega

theorem raisedMask_correct {es : ExactPath.IntervalExperiment.Order} {n gap : Nat}
    (hn : n≤16) (he : ExactPath.IntervalExperiment.Bounded n es) (hg : gap≤16)
    (size : Nat) : raisedMask (edgeMask es) size gap=edgeMask (raised es size gap) := by
  induction es with
  | nil =>
    change raisedMask 0 size gap=0
    simp [raisedMask]
  | cons e es ih =>
    have hb := he e (by simp)
    have ht : ExactPath.IntervalExperiment.Bounded n es := fun a ha=>he a (by simp [ha])
    change raisedMask ((2^edgeIndex e) ||| edgeMask es) size gap=
      (2^edgeIndex (raiseRank size gap e.1,raiseRank size gap e.2)) ||| edgeMask (raised es size gap)
    rw [raisedMask_or,raisedMask_edge hb.1 (by omega) hg,ih ht]

theorem shiftedMask_correct (es : Order) (gap : Nat) :
    shiftedMask (edgeMask es) gap=edgeMask (es.map (fun e=>(gap+e.1,gap+e.2))) := by
  induction es with
  | nil => simp [edgeMask,shiftedMask]
  | cons e es ih =>
    simp only [edgeMask,List.map_cons,shiftedMask,Nat.shiftLeft_or_distrib] at *
    rw [ih,power_shift]
    congr 2
    unfold edgeIndex
    omega


theorem reflected_raiseRank {b gap rank : Nat} (hg : gap≤b) (hr : rank<b) (size : Nat) :
    b+size-1-raiseRank size gap rank=raiseRank size (b-gap) (b-1-rank) := by
  unfold raiseRank
  by_cases h : gap≤rank
  · have hmirror : ¬b-gap≤b-1-rank := by omega
    simp only [h,hmirror,↓reduceIte,Nat.add_zero]
    omega
  · have hmirror : b-gap≤b-1-rank := by omega
    simp only [h,hmirror,↓reduceIte,Nat.add_zero]
    omega

theorem reflected_raised {b gap : Nat} {es : ExactPath.IntervalExperiment.Order}
    (hb : ExactPath.IntervalExperiment.Bounded b es) (hg : gap≤b) (size : Nat) :
    reflectEdges (b+size-1) (raised es size gap)=
      raised (reflectEdges (b-1) es) size (b-gap) := by
  simp only [reflectEdges,raised,List.map_map]
  apply List.map_congr_left
  intro e he
  have h := hb e he
  apply Prod.ext
  · exact reflected_raiseRank hg h.2 size
  · exact reflected_raiseRank hg (by omega) size

theorem reflectedRaisedMask_correct {b gap : Nat} {es : ExactPath.IntervalExperiment.Order}
    (hbpos : 0<b) (hbsmall : b≤16) (hb : ExactPath.IntervalExperiment.Bounded b es)
    (hg : gap≤b) (size : Nat) :
    edgeMask (reflectEdges (b+size-1) (raised es size gap))=
      raisedMask (edgeMask (reflectEdges (b-1) es)) size (b-gap) := by
  rw [reflected_raised hb hg]
  have hbr : ExactPath.IntervalExperiment.Bounded b (reflectEdges (b-1) es) := by
    have hbm : b-1+1=b := by omega
    have := rawReflection_bounded (m:=b-1) (by simpa only [hbm] using hb)
    simpa only [hbm] using this
  exact (raisedMask_correct hbsmall hbr (by omega) size).symm

theorem placeInner_mask {size : Nat} {es : ExactPath.IntervalExperiment.Order}
    (hb : ExactPath.IntervalExperiment.Bounded size es) (gap : Nat) (flip : Bool) :
    edgeMask (placeInner es size gap flip)=
      shiftedMask (edgeMask (if flip then reflectEdges (size-1) es else es)) gap := by
  cases flip
  · exact (shiftedMask_correct es gap).symm
  · have heq : placeInner es size gap true=
        (reflectEdges (size-1) es).map (fun e=>(gap+e.1,gap+e.2)) := by
      simp only [placeInner,↓reduceIte,reflectEdges,List.map_map]
      apply List.map_congr_left
      intro e he
      have h := hb e he
      apply Prod.ext <;> dsimp only [Function.comp_apply] <;> omega
    rw [heq]
    exact (shiftedMask_correct _ _).symm

theorem reflect_placeInner {n size gap : Nat} {es : ExactPath.IntervalExperiment.Order}
    (hb : ExactPath.IntervalExperiment.Bounded size es) (hg : gap+size≤n) (flip : Bool) :
    reflectEdges (n-1) (placeInner es size gap flip)=
      placeInner es size (n-size-gap) (!flip) := by
  cases flip <;>
    simp only [placeInner,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,
      reflectEdges,List.map_map] <;>
    apply List.map_congr_left <;> intro e he <;>
    have h := hb e he <;> apply Prod.ext <;> dsimp only [Function.comp_apply] <;> omega

#print axioms raisedMask_correct
#print axioms reflectedRaisedMask_correct
#print axioms placeInner_mask
#print axioms reflect_placeInner
end ExactPath.IntervalExperiment.Kernel
