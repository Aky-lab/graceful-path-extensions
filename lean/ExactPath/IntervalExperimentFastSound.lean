import ExactPath.IntervalExperimentFastCanonical
import ExactPath.IntervalExperimentKernelCardinality

namespace ExactPath.IntervalExperiment.Kernel
set_option maxHeartbeats 0

theorem KeyTree.contains_mem {t : KeyTree} {key : Nat} (h : t.contains key=true) :
    key∈t.toPublic.keys :=
  ExactPath.IntervalExperiment.KeyTree.contains_sound (by simpa only [KeyTree.public_contains] using h)

theorem localCutCheck_public {outer : Order} {size : Nat} {cut : Cut}
    (h : localCutCheck outer size cut=true) :
    cut.toPublic∈ExactPath.IntervalExperiment.cuts outer size := by
  rw [← cuts_eq]
  exact List.mem_map.mpr ⟨cut,localCutCheck_sound h,rfl⟩

/-- A candidate is certified by its canonical tuple and exact reflection key;
its own reachability is the conclusion, never a premise. -/
theorem fastWitnessCheck_sound {C : Nat → KeyTree} {n code : Nat} {cached : CachedJoinWitness}
    (hn : n≤16)
    (hprev : ∀ k, k<n → ExactPath.IntervalExperiment.KeysSound (fun j=>(C j).toPublic) k)
    (h : fastWitnessCheck C n code cached=true) :
    ExactPath.IntervalExperiment.Reachable n (decodeOrder (n-1) code) ∧
      orderCode (decodeOrder (n-1) code)=code := by
  simp only [fastWitnessCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hcanonical,hs⟩,ho⟩,hi⟩,hc⟩,hkey⟩ := h
  obtain ⟨hnpos,hb,hnd,hcanonical,hcode⟩ := canonicalCheck_sound hn hcanonical
  have hout : ExactPath.IntervalExperiment.Reachable (n-cached.joinWitness.size)
      (decodeOrder (n-cached.joinWitness.size-1) cached.joinWitness.outerCode) := by
    rw [decodeOrder_eq]
    exact (hprev _ (by omega) _ (KeyTree.contains_mem ho)).1
  have hin : ExactPath.IntervalExperiment.Reachable cached.joinWitness.size
      (decodeOrder (cached.joinWitness.size-1) cached.joinWitness.innerCode) := by
    rw [decodeOrder_eq]
    exact (hprev _ hs.2 _ (KeyTree.contains_mem hi)).1
  have hcut := localCutCheck_public hc
  let output := ExactPath.IntervalExperiment.join
    (decodeOrder (n-cached.joinWitness.size-1) cached.joinWitness.outerCode)
    (decodeOrder (cached.joinWitness.size-1) cached.joinWitness.innerCode)
    cached.joinWitness.size cached.joinWitness.cut.toPublic cached.joinWitness.flipped
  let raw := rawJoin
    (decodeOrder (n-cached.joinWitness.size-1) cached.joinWitness.outerCode)
    (decodeOrder (cached.joinWitness.size-1) cached.joinWitness.innerCode)
    cached.joinWitness.size cached.joinWitness.cut cached.joinWitness.flipped
  have houtcome : ExactPath.IntervalExperiment.Reachable n output :=
    .join hs.1 hs.2 hout hin hcut cached.joinWitness.flipped
  have hnormalize : ExactPath.IntervalExperiment.normalize raw=output := rfl
  have hrawlength : raw.length+1=n := by
    have hl : output.length=raw.length := by
      exact ExactPath.IntervalExperiment.normalize_length raw
    exact (congrArg (fun k : Nat=>k+1) hl.symm).trans houtcome.length.2
  have hrawbounded : ExactPath.IntervalExperiment.Bounded (raw.length+1) raw := by
    rw [hrawlength]
    exact (ExactPath.IntervalExperiment.join_raw_invariants hs.1 hs.2 hout.length.2 hin.length.2
      hout.bounded hin.bounded hout.nodup hin.nodup hcut cached.joinWitness.flipped).1
  have hnormalkey : reflectionKey (n-1) output=reflectionKey (n-1) raw := by
    have hh := reflectionKey_normalize hrawbounded
    rw [hnormalize] at hh
    change reflectionKey raw.length output=reflectionKey raw.length raw at hh
    rw [Nat.eq_sub_of_add_eq hrawlength] at hh
    exact hh
  have hlen : (decodeOrder (n-1) code).length+1=n := by
    have hl := (congrArg List.length (decodeOrder_eq (n-1) code)).trans
      (ExactPath.IntervalExperiment.decodeOrder_length (n-1) code)
    omega
  have heq : decodeOrder (n-1) code=output :=
    reflectionKey_injective_canonical hn hb houtcome.bounded hnd houtcome.nodup
      hlen houtcome.length.2 hcanonical houtcome.normalized (hkey.trans hnormalkey.symm)
  exact ⟨heq.symm ▸ houtcome,hcode⟩

theorem FastWitnessTree.checkAll_sound {C : Nat → KeyTree} {n : Nat} {t : FastWitnessTree}
    (hn : n≤16)
    (hprev : ∀ k, k<n → ExactPath.IntervalExperiment.KeysSound (fun j=>(C j).toPublic) k)
    (h : t.checkAll C n=true) :
    ∀ code∈t.forget.toPublic.keys,
      ExactPath.IntervalExperiment.Reachable n (decodeOrder (n-1) code) ∧
        orderCode (decodeOrder (n-1) code)=code := by
  induction t with
  | nil => simp [forget,KeyTree.toPublic,ExactPath.IntervalExperiment.KeyTree.keys]
  | node l key w r ihl ihr =>
    simp only [checkAll,Bool.and_eq_true] at h
    intro code hc
    simp only [forget,KeyTree.toPublic,ExactPath.IntervalExperiment.KeyTree.keys,
      List.mem_append,List.mem_cons] at hc
    rcases hc with hc | rfl | hc
    · exact ihl h.1.1 _ hc
    · exact fastWitnessCheck_sound hn hprev h.1.2
    · exact ihr h.2 _ hc

/-- Every successful secondary-index lookup points to a checked literal state.
The index is not assumed collision-free or even ordered: lookup soundness and
these explicit per-entry equations are all the mathematical proof needs. -/
theorem MaskIndex.checkAll_sound {C : Nat → KeyTree} {n : Nat} {t : MaskIndex}
    (h : t.checkAll C n=true) :
    ∀ key∈t.forget.toPublic.keys, ∃ code∈(C n).toPublic.keys,
      reflectionKey (n-1) (decodeOrder (n-1) code)=key := by
  induction t with
  | nil => simp [forget,KeyTree.toPublic,ExactPath.IntervalExperiment.KeyTree.keys]
  | node l key code r ihl ihr =>
    simp only [checkAll,Bool.and_eq_true,beq_iff_eq] at h
    intro k hk
    simp only [forget,KeyTree.toPublic,ExactPath.IntervalExperiment.KeyTree.keys,
      List.mem_append,List.mem_cons] at hk
    rcases hk with hk | rfl | hk
    · exact ihl h.1.1 _ hk
    · exact ⟨code,KeyTree.contains_mem h.1.2.1,h.1.2.2⟩
    · exact ihr h.2 _ hk

end ExactPath.IntervalExperiment.Kernel
