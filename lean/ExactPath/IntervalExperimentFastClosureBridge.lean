import ExactPath.IntervalExperimentFastSound
import ExactPath.IntervalExperimentBitsetTransformBridge
import ExactPath.IntervalExperimentFastShiftKernel

namespace ExactPath.IntervalExperiment.Kernel
set_option maxHeartbeats 0

/-- The two reflected placement choices, expressed using exact bitmap shifts. -/
def shiftedJoinKey (n size : Nat) (es fs : Order) (cut : Cut) (flip : Bool) : Nat :=
  let direct := raisedMask (edgeMask es) size cut.gap ||| 2^(edgeIndex cut.bridge)
  let reflected := raisedMask (edgeMask (reflectEdges (n-size-1) es)) size (n-size-cut.gap) |||
    2^(edgeIndex (n-1-cut.bridge.2,n-1-cut.bridge.1))
  max (direct ||| shiftedMask (edgeMask (if flip then reflectEdges (size-1) fs else fs)) cut.gap)
    (reflected ||| shiftedMask (edgeMask (if !flip then reflectEdges (size-1) fs else fs)) (n-size-cut.gap))

theorem shiftedJoinKey_correct {n size : Nat} {es fs : ExactPath.IntervalExperiment.Order}
    {cut : Cut} (hn : n≤16) (hs : 0<size) (hsize : size<n)
    (hout : ExactPath.IntervalExperiment.Reachable (n-size) es)
    (hin : ExactPath.IntervalExperiment.Reachable size fs)
    (hc : cut.toPublic∈ExactPath.IntervalExperiment.cuts es size) (flip : Bool) :
    shiftedJoinKey n size es fs cut flip=reflectionKey (n-1) (rawJoin es fs size cut flip) := by
  have hg : cut.gap≤n-size := by
    have hgap := (ExactPath.IntervalExperiment.cuts_bounds hc).1
    have hlength := hout.length.2
    change cut.gap≤es.length+1 at hgap
    omega
  have hreflect : edgeMask (reflectEdges (n-1) (raised es size cut.gap))=
      raisedMask (edgeMask (reflectEdges (n-size-1) es)) size (n-size-cut.gap) := by
    have hh := reflectedRaisedMask_correct (by omega : 0<n-size) (by omega : n-size≤16)
      hout.bounded hg size
    simpa only [Nat.sub_add_cancel (Nat.le_of_lt hsize)] using hh
  unfold reflectionKey rawJoin
  simp only [edgeMask_append,reflectEdges,List.map_append,List.map_cons,List.map_nil,
    edgeMask,Nat.or_zero]
  change shiftedJoinKey n size es fs cut flip=
    max ((edgeMask (raised es size cut.gap) ||| 2^edgeIndex cut.bridge) |||
      edgeMask (placeInner fs size cut.gap flip))
      ((edgeMask (reflectEdges (n-1) (raised es size cut.gap)) |||
        2^edgeIndex (n-1-cut.bridge.2,n-1-cut.bridge.1)) |||
        edgeMask (reflectEdges (n-1) (placeInner fs size cut.gap flip)))
  rw [←raisedMask_correct (by omega) hout.bounded (by omega) size,hreflect,
    placeInner_mask hin.bounded,reflect_placeInner hin.bounded (by omega),placeInner_mask hin.bounded]
  rfl

theorem KeyTree.all_public_iff (t : KeyTree) (p : Nat → Bool) :
    t.all p=true ↔ ∀ k∈t.toPublic.keys,p k=true := by
  rw [←KeyTree.public_all]
  exact ExactPath.IntervalExperiment.KeyTree.all_iff _ _

/-- Both orientations are covered, including the single-check symmetric case. -/
theorem shiftRectangle_contains {M : Nat → KeyTree} {n size outerCode innerCode : Nat}
    {outer inner : KeyTree} {cut : Cut}
    (ho : outerCode∈outer.toPublic.keys) (hi : innerCode∈inner.toPublic.keys)
    (hc : cut∈cuts (decodeOrder (n-size-1) outerCode) size)
    (h : shiftRectangle M n size outer inner=true) (flip : Bool) :
    (M n).contains (shiftedJoinKey n size (decodeOrder (n-size-1) outerCode)
      (decodeOrder (size-1) innerCode) cut flip)=true := by
  unfold shiftRectangle at h
  have houter := (KeyTree.all_public_iff _ _).mp h outerCode ho
  have hcut := List.all_eq_true.mp houter cut hc
  have hinner := (KeyTree.all_public_iff _ _).mp hcut innerCode hi
  dsimp only at hinner
  split_ifs at hinner with heq
  · have hm := beq_iff_eq.mp heq
    cases flip <;> simpa only [shiftedJoinKey,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,↓reduceIte,hm] using hinner
  · have hh := Bool.and_eq_true_iff.mp hinner
    cases flip
    · exact hh.1
    · exact hh.2

/-- A checked secondary-index match identifies the actual literal normalized
rank tuple; no injectivity of a heuristic fingerprint is assumed. -/
theorem index_match_mem {C : Nat → KeyTree} {n : Nat} {index : MaskIndex}
    {es : ExactPath.IntervalExperiment.Order} (hn : n≤16)
    (hsound : ExactPath.IntervalExperiment.KeysSound (fun j=>(C j).toPublic) n)
    (hindex : index.checkAll C n=true) (he : ExactPath.IntervalExperiment.Reachable n es)
    (hmem : index.forget.contains (reflectionKey (n-1) es)=true) :
    ExactPath.IntervalExperiment.orderCode es∈(C n).toPublic.keys := by
  obtain ⟨code,hcode,hkey⟩ := MaskIndex.checkAll_sound hindex _ (KeyTree.contains_mem hmem)
  have hs := hsound code hcode
  have hdecode : ExactPath.IntervalExperiment.Reachable n (decodeOrder (n-1) code) := by
    simpa only [decodeOrder_eq] using hs.1
  have heq := reflectionKey_injective_canonical hn hdecode.bounded he.bounded
    hdecode.nodup he.nodup hdecode.length.2 he.length.2 hdecode.normalized he.normalized hkey
  have hactual : ExactPath.IntervalExperiment.orderCode es=code := by
    rw [←heq,decodeOrder_eq]
    exact hs.2
  simpa only [hactual] using hcode

/-- Exhaustive shifted rectangles imply closure under the literal join rule. -/
theorem shiftClosure_complete {C : Nat → KeyTree} {I : Nat → MaskIndex}
    {n size : Nat} {outer inside : ExactPath.IntervalExperiment.Order}
    {cut : ExactPath.IntervalExperiment.Cut} (flip : Bool) (hn : n≤16)
    (hs : 0<size) (hsize : size<n)
    (hout : ExactPath.IntervalExperiment.Reachable (n-size) outer)
    (hin : ExactPath.IntervalExperiment.Reachable size inside)
    (ho : ExactPath.IntervalExperiment.orderCode outer∈(C (n-size)).toPublic.keys)
    (hi : ExactPath.IntervalExperiment.orderCode inside∈(C size).toPublic.keys)
    (hc : cut∈ExactPath.IntervalExperiment.cuts outer size)
    (hsound : ExactPath.IntervalExperiment.KeysSound (fun j=>(C j).toPublic) n)
    (hindex : (I n).checkAll C n=true)
    (h : shiftClosureCheck C (fun j=>(I j).forget) n=true) :
    ExactPath.IntervalExperiment.orderCode (ExactPath.IntervalExperiment.join outer inside size cut flip)
      ∈(C n).toPublic.keys := by
  let ck : Cut := ⟨cut.gap,cut.bridge⟩
  have hk : ck.toPublic=cut := by cases cut; rfl
  have hck : ck∈cuts outer size := by
    have hm : cut∈(cuts outer size).map Cut.toPublic := by rw [cuts_eq]; exact hc
    obtain ⟨c,hm,heq⟩ := List.mem_map.mp hm
    have heq' : c=ck := by cases c; cases cut; cases heq; rfl
    simpa only [heq'] using hm
  have hsizecheck := List.all_eq_true.mp h size (ExactPath.IntervalExperiment.mem_sizes.mpr ⟨hs,hsize⟩)
  have hdecodeOuter : decodeOrder (n-size-1) (ExactPath.IntervalExperiment.orderCode outer)=outer := by
    rw [decodeOrder_eq]
    exact ExactPath.IntervalExperiment.reachable_decode (by omega) hout
  have hdecodeInner : decodeOrder (size-1) (ExactPath.IntervalExperiment.orderCode inside)=inside := by
    rw [decodeOrder_eq]
    exact ExactPath.IntervalExperiment.reachable_decode (by omega) hin
  have hlookup := shiftRectangle_contains ho hi (by simpa only [hdecodeOuter] using hck) hsizecheck flip
  rw [hdecodeOuter,hdecodeInner,shiftedJoinKey_correct hn hs hsize hout hin (by simpa only [hk] using hc)] at hlookup
  have hreach := ExactPath.IntervalExperiment.Reachable.join hs hsize hout hin hc flip
  have hrawbounded := (ExactPath.IntervalExperiment.join_raw_invariants hs hsize hout.length.2 hin.length.2
    hout.bounded hin.bounded hout.nodup hin.nodup hc flip).1
  have hrawlength : (rawJoin outer inside size ck flip).length+1=n := by
    have hh : (ExactPath.IntervalExperiment.join outer inside size cut flip).length=
        (rawJoin outer inside size ck flip).length := by
      exact ExactPath.IntervalExperiment.normalize_length (rawJoin outer inside size ck flip)
    exact (congrArg (fun k : Nat=>k+1) hh.symm).trans hreach.length.2
  have hrawbounded' : ExactPath.IntervalExperiment.Bounded
      ((rawJoin outer inside size ck flip).length+1) (rawJoin outer inside size ck flip) := by
    rw [hrawlength]
    exact hrawbounded
  have hkey := reflectionKey_normalize hrawbounded'
  change reflectionKey ((rawJoin outer inside size ck flip).length)
      (ExactPath.IntervalExperiment.join outer inside size cut flip)=
      reflectionKey ((rawJoin outer inside size ck flip).length) (rawJoin outer inside size ck flip) at hkey
  have hkey' : reflectionKey (n-1) (ExactPath.IntervalExperiment.join outer inside size cut flip)=
      reflectionKey (n-1) (rawJoin outer inside size ck flip) := by
    rw [Nat.eq_sub_of_add_eq hrawlength] at hkey
    exact hkey
  exact index_match_mem hn hsound hindex hreach (by simpa only [hkey'] using hlookup)

end ExactPath.IntervalExperiment.Kernel
