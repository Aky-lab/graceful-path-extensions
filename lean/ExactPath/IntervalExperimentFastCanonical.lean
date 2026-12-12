import ExactPath.IntervalExperimentFastKernel
import ExactPath.IntervalExperimentBitsetBridge

namespace ExactPath.IntervalExperiment.Kernel
set_option maxHeartbeats 0
local instance fastCanonicalOrd : Ord Edge := lexOrd

 theorem strictEdges_pairwise {es : Order} (hs : strictEdges es=true) :
    es.Pairwise (fun a b => edgeIndex a<edgeIndex b) := by
  induction es with
  | nil => simp
  | cons a es ih =>
    cases es with
    | nil => simp
    | cons b bs =>
      change (decide (edgeIndex a<edgeIndex b) && strictEdges (b::bs))=true at hs
      obtain ⟨hab,hrest⟩ := Bool.and_eq_true_iff.mp hs
      have hab' : edgeIndex a<edgeIndex b := of_decide_eq_true hab
      have hp := ih hrest
      refine List.pairwise_cons.mpr ⟨?_,hp⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hab'
      · exact lt_trans hab' ((List.pairwise_cons.mp hp).1 c hc)

 theorem strictEdges_nodup {es : Order} (hs : strictEdges es=true) : es.Nodup := by
  apply (strictEdges_pairwise hs).imp
  intro a b hab heq
  subst b
  exact (lt_irrefl _ hab)

 theorem strictEdges_sorted {n : Nat} {es : Order} (hn : n≤16)
    (hb : ExactPath.IntervalExperiment.Bounded n es) (hs : strictEdges es=true) :
    es.Pairwise (fun a b : ExactPath.IntervalExperiment.Edge => a ≤ b) := by
  apply (strictEdges_pairwise hs).imp_of_mem
  intro a b ha hb' hab
  have hba := hb a ha
  have hbb := hb b hb'
  rw [Prod.Lex.le_iff]
  change a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 ≤ b.2
  dsimp only [edgeIndex] at hab
  omega

 theorem strictEdges_sort_eq {n : Nat} {es : Order} (hn : n≤16)
    (hb : ExactPath.IntervalExperiment.Bounded n es) (hs : strictEdges es=true) :
    ExactPath.IntervalExperiment.sortEdges es=es := by
  rw [ExactPath.IntervalExperiment.sortEdges_eq]
  exact (strictEdges_sorted hn hb hs).insertionSort_eq

/-- Every cached reflected tuple is checked by exact bounded edge-set equality.
The Boolean certificate proves the literal canonical tuple, not just a hash. -/
theorem canonicalCheck_sound {n code reflectedCode : Nat} (hn : n≤16)
    (h : canonicalCheck n code reflectedCode=true) :
    0<n ∧ ExactPath.IntervalExperiment.Bounded n (decodeOrder (n-1) code) ∧
    (decodeOrder (n-1) code).Nodup ∧
    ExactPath.IntervalExperiment.normalize (decodeOrder (n-1) code)=decodeOrder (n-1) code ∧
    orderCode (decodeOrder (n-1) code)=code := by
  let es := decodeOrder (n-1) code
  let fs := decodeOrder (n-1) reflectedCode
  change (((((((decide (0<n) && es.all (fun e=>decide (e.1<e.2 ∧ e.2<n))) &&
      strictEdges es) && fs.all (fun e=>decide (e.1<e.2 ∧ e.2<n))) && strictEdges fs) &&
      (edgeMask fs == edgeMask (reflectEdges (n-1) es))) && lexLE es fs) &&
      (orderCode es == code))=true at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hpos,he⟩,hes⟩,hf⟩,hfs⟩,hm⟩,hl⟩,hc⟩ := h
  have hbe : ExactPath.IntervalExperiment.Bounded n es := he
  have hbf : ExactPath.IntervalExperiment.Bounded n fs := hf
  have hn' : (n-1)+1=n := by omega
  have hbe' : ExactPath.IntervalExperiment.Bounded ((n-1)+1) es := by
    simpa only [hn'] using hbe
  have hre : ExactPath.IntervalExperiment.Bounded n (reflectEdges (n-1) es) := by
    simpa only [hn'] using rawReflection_bounded hbe'
  have hne := strictEdges_nodup hes
  have hnf := strictEdges_nodup hfs
  have hnr : (reflectEdges (n-1) es).Nodup :=
    rawReflection_nodup hbe' hne
  have hp := edgeMask_perm (fun e hem => lt_of_lt_of_le (hbf e hem).2 hn)
    (fun e hem => lt_of_lt_of_le (hre e hem).2 hn) hnf hnr hm
  have hr : ExactPath.IntervalExperiment.sortEdges (reflectEdges (n-1) es)=fs :=
    (ExactPath.IntervalExperiment.sortEdges_eq_of_perm hp.symm).trans
      (strictEdges_sort_eq hn hbf hfs)
  have hlen : es.length=n-1 := by
    exact (congrArg List.length (decodeOrder_eq (n-1) code)).trans
      (ExactPath.IntervalExperiment.decodeOrder_length (n-1) code)
  refine ⟨hpos,hbe,hne,?_,hc⟩
  change ExactPath.IntervalExperiment.normalize es=es
  unfold ExactPath.IntervalExperiment.normalize
  rw [ExactPath.IntervalExperiment.bounded_orient_id hbe,strictEdges_sort_eq hn hbe hes]
  change (if ExactPath.IntervalExperiment.lexLE es
      (ExactPath.IntervalExperiment.sortEdges (ExactPath.IntervalExperiment.reflectEdges es.length es))
    then es else ExactPath.IntervalExperiment.sortEdges
      (ExactPath.IntervalExperiment.reflectEdges es.length es))=es
  have hr' : ExactPath.IntervalExperiment.sortEdges
      (ExactPath.IntervalExperiment.reflectEdges es.length es)=fs := by
    rw [hlen]
    exact hr
  rw [hr']
  change (if lexLE es fs then es else fs)=es
  rw [hl]
  rfl

 theorem localCutCheck_sound {outer : Order} {size : Nat} {cut : Cut}
    (h : localCutCheck outer size cut=true) : cut∈cuts outer size := by
  simp only [localCutCheck,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at h
  obtain ⟨⟨hg,hgood⟩,j,hj,e,he,heq⟩ := h
  subst e
  unfold cuts
  apply List.mem_flatMap.mpr
  refine ⟨cut.gap,List.mem_range.mpr hg,?_⟩
  rw [hgood]
  apply List.mem_flatMap.mpr
  refine ⟨j,hj,List.mem_map.mpr ⟨cut.bridge,he,?_⟩⟩
  cases cut
  rfl

end ExactPath.IntervalExperiment.Kernel
