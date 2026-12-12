import ExactPath.IntervalExperimentBitsetKernel
import ExactPath.IntervalExperimentKernelBridge
import ExactPath.IntervalExperimentReflection
import Mathlib.Data.Nat.Bitwise

namespace ExactPath.IntervalExperiment.Kernel
set_option maxHeartbeats 0

@[simp] theorem edgeMask_testBit (es : Order) (k : Nat) :
    (edgeMask es).testBit k=true ↔ ∃ e∈es, edgeIndex e=k := by
  induction es with
  | nil => simp [edgeMask]
  | cons e es ih =>
    simp [edgeMask,Nat.testBit_two_pow,ih,or_assoc]

theorem edgeMask_congr {es fs : Order} (h : ∀ e, e∈es ↔ e∈fs) :
    edgeMask es=edgeMask fs := by
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  simp only [edgeMask_testBit]
  constructor
  · rintro ⟨e,he,hk⟩
    exact ⟨e,(h e).mp he,hk⟩
  · rintro ⟨e,he,hk⟩
    exact ⟨e,(h e).mpr he,hk⟩

theorem edgeIndex_injective {e f : Edge} (he : e.2<16) (hf : f.2<16)
    (h : edgeIndex e=edgeIndex f) : e=f := by
  unfold edgeIndex at h
  apply Prod.ext <;> omega

theorem edgeMask_mem_iff {es fs : Order}
    (he : ∀ e∈es,e.2<16) (hf : ∀ e∈fs,e.2<16)
    (h : edgeMask es=edgeMask fs) : ∀ e, e∈es ↔ e∈fs := by
  have one {as bs : Order} (ha : ∀ e∈as,e.2<16) (hb : ∀ e∈bs,e.2<16)
      (hab : edgeMask as=edgeMask bs) (e : Edge) (hem : e∈as) : e∈bs := by
    have hk : (edgeMask as).testBit (edgeIndex e)=true :=
      (edgeMask_testBit _ _).mpr ⟨e,hem,rfl⟩
    rw [hab] at hk
    obtain ⟨f,hfm,hef⟩ := (edgeMask_testBit _ _).mp hk
    have hfe : f=e := edgeIndex_injective (hb _ hfm) (ha _ hem) hef
    simpa only [hfe] using hfm
  exact fun e=>⟨one he hf h e,one hf he h.symm e⟩

theorem edgeMask_perm {es fs : Order}
    (he : ∀ e∈es,e.2<16) (hf : ∀ e∈fs,e.2<16)
    (hne : es.Nodup) (hnf : fs.Nodup) (h : edgeMask es=edgeMask fs) : es.Perm fs :=
  List.perm_ext_iff_of_nodup hne hnf |>.mpr (edgeMask_mem_iff he hf h)

theorem edgeMask_sort (es : ExactPath.IntervalExperiment.Order) :
    edgeMask (ExactPath.IntervalExperiment.sortEdges es)=edgeMask es :=
  edgeMask_congr (fun e=>ExactPath.IntervalExperiment.sortEdges_mem e es)

@[simp] theorem edgeMask_append (es fs : Order) :
    edgeMask (es++fs)=edgeMask es ||| edgeMask fs := by
  induction es with
  | nil => simp [edgeMask]
  | cons e es ih => simp [edgeMask,ih,Nat.or_assoc]


theorem edgeMask_of_perm {es fs : Order} (h : es.Perm fs) : edgeMask es=edgeMask fs :=
  edgeMask_congr (fun _=>h.mem_iff)

theorem reflectionKey_sort (m : Nat) (es : ExactPath.IntervalExperiment.Order) :
    reflectionKey m (ExactPath.IntervalExperiment.sortEdges es)=reflectionKey m es := by
  unfold reflectionKey
  rw [edgeMask_sort]
  congr 1
  exact edgeMask_of_perm ((ExactPath.IntervalExperiment.sortEdges_perm es).map
    (fun e : Edge=>(m-e.2,m-e.1)))

theorem rawReflection_bounded {m : Nat} {es : ExactPath.IntervalExperiment.Order}
    (h : ExactPath.IntervalExperiment.Bounded (m+1) es) :
    ExactPath.IntervalExperiment.Bounded (m+1) (reflectEdges m es) := by
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  have hh := h a ha
  dsimp only
  omega

theorem rawReflection_nodup {m : Nat} {es : ExactPath.IntervalExperiment.Order}
    (h : ExactPath.IntervalExperiment.Bounded (m+1) es) (hn : es.Nodup) :
    (reflectEdges m es).Nodup := by
  apply List.Nodup.map_on _ hn
  intro a ha b hb heq
  have hba := h a ha
  have hbb := h b hb
  have hx := congrArg Prod.fst heq
  have hy := congrArg Prod.snd heq
  apply Prod.ext <;> dsimp only at hx hy ⊢ <;> omega

theorem reflectionKey_reflect {m : Nat} {es : ExactPath.IntervalExperiment.Order}
    (h : ExactPath.IntervalExperiment.Bounded (m+1) es) :
    reflectionKey m (reflectEdges m es)=reflectionKey m es := by
  have hh : reflectEdges m (reflectEdges m es)=es :=
    ExactPath.IntervalExperiment.reflectEdges_involutive h
  simp only [reflectionKey,hh]
  exact max_comm _ _

theorem reflectionKey_normalize {es : ExactPath.IntervalExperiment.Order}
    (h : ExactPath.IntervalExperiment.Bounded (es.length+1) es) :
    reflectionKey es.length (ExactPath.IntervalExperiment.normalize es)=reflectionKey es.length es := by
  unfold ExactPath.IntervalExperiment.normalize
  rw [ExactPath.IntervalExperiment.bounded_orient_id h]
  dsimp only
  split
  · exact reflectionKey_sort _ _
  · rw [reflectionKey_sort]
    exact (reflectionKey_reflect (ExactPath.IntervalExperiment.bounded_sort h)).trans
      (reflectionKey_sort _ _)

theorem normalize_perm {es fs : ExactPath.IntervalExperiment.Order} (h : es.Perm fs) :
    ExactPath.IntervalExperiment.normalize es=ExactPath.IntervalExperiment.normalize fs := by
  have hd := ExactPath.IntervalExperiment.sortEdges_eq_of_perm
    (h.map ExactPath.IntervalExperiment.orientEdge)
  unfold ExactPath.IntervalExperiment.normalize
  rw [hd,h.length_eq]

theorem normalize_rawReflection {es : ExactPath.IntervalExperiment.Order}
    (h : ExactPath.IntervalExperiment.Bounded (es.length+1) es) :
    ExactPath.IntervalExperiment.normalize (reflectEdges es.length es)=
      ExactPath.IntervalExperiment.normalize es := by
  have hr : ExactPath.IntervalExperiment.Bounded ((reflectEdges es.length es).length+1)
      (reflectEdges es.length es) := by
    simpa only [reflectEdges,List.length_map] using rawReflection_bounded h
  exact (ExactPath.IntervalExperiment.normalize_sort hr).symm.trans
    (ExactPath.IntervalExperiment.normalize_reflection h)

/-- Exact injectivity of the numerical reflection key on literal canonical
states. No collision-free hash premise or enumeration premise is present. -/
theorem reflectionKey_injective_canonical {n : Nat} {es fs : ExactPath.IntervalExperiment.Order}
    (hn : n≤16)
    (he : ExactPath.IntervalExperiment.Bounded n es)
    (hf : ExactPath.IntervalExperiment.Bounded n fs)
    (hne : es.Nodup) (hnf : fs.Nodup)
    (hle : es.length+1=n) (hlf : fs.length+1=n)
    (hce : ExactPath.IntervalExperiment.normalize es=es)
    (hcf : ExactPath.IntervalExperiment.normalize fs=fs)
    (hk : reflectionKey (n-1) es=reflectionKey (n-1) fs) : es=fs := by
  have choose (xs : ExactPath.IntervalExperiment.Order)
      (hb : ExactPath.IntervalExperiment.Bounded n xs) (hnd : xs.Nodup)
      (hl : xs.length+1=n) (hc : ExactPath.IntervalExperiment.normalize xs=xs) :
      ∃ as : ExactPath.IntervalExperiment.Order,
        (∀ e∈as,e.2<16) ∧ as.Nodup ∧ ExactPath.IntervalExperiment.normalize as=xs ∧
          edgeMask as=reflectionKey (n-1) xs := by
    have hm : n-1=xs.length := by omega
    have hb' : ExactPath.IntervalExperiment.Bounded (xs.length+1) xs := by simpa only [hl] using hb
    by_cases hh : edgeMask xs≤edgeMask (reflectEdges (n-1) xs)
    · refine ⟨reflectEdges (n-1) xs,?_,?_,?_,?_⟩
      · intro e hem
        have hbr := rawReflection_bounded hb'
        have := hbr e (by simpa only [hm] using hem)
        omega
      · simpa only [hm] using rawReflection_nodup hb' hnd
      · rw [hm,normalize_rawReflection hb',hc]
      · simp [reflectionKey,max_eq_right hh]
    · exact ⟨xs,fun e hem=>lt_of_lt_of_le (hb e hem).2 hn,hnd,hc,
        by simp [reflectionKey,max_eq_left (by omega : edgeMask (reflectEdges (n-1) xs)≤edgeMask xs)]⟩
  obtain ⟨as,has,hna,hca,hka⟩ := choose es he hne hle hce
  obtain ⟨bs,hbs,hnb,hcb,hkb⟩ := choose fs hf hnf hlf hcf
  have hp := edgeMask_perm has hbs hna hnb (hka.trans (hk.trans hkb.symm))
  simpa only [hca,hcb] using normalize_perm hp

#print axioms reflectionKey_injective_canonical
end ExactPath.IntervalExperiment.Kernel
