import ExactPath.IntervalExperimentKeyTree
import ExactPath.IntervalExperimentDecoding
import ExactPath.IntervalExperimentCatalogueBounds
import ExactPath.IntervalExperimentCardinality

namespace ExactPath.IntervalExperiment
set_option maxHeartbeats 0

structure JoinWitness where
  size : ℕ
  outerCode : ℕ
  innerCode : ℕ
  cut : Cut
  flipped : Bool

def witnessOrder (n : ℕ) (w : JoinWitness) : Order :=
  join (decodeOrder (n-w.size-1) w.outerCode) (decodeOrder (w.size-1) w.innerCode)
    w.size w.cut w.flipped

/-- Every parent lookup, the literal chosen cut, and the final normalized
edge-list code are checked. No externally asserted derivation is trusted. -/
def witnessCheck (C : ℕ → KeyTree) (n key : ℕ) (w : JoinWitness) : Bool :=
  decide (0<w.size ∧ w.size<n) &&
  (C (n-w.size)).contains w.outerCode && (C w.size).contains w.innerCode &&
  (cuts (decodeOrder (n-w.size-1) w.outerCode) w.size).any (fun c => decide (c=w.cut)) &&
  (orderCode (witnessOrder n w) == key)

def KeysSound (C : ℕ → KeyTree) (n : ℕ) : Prop :=
  ∀ key∈(C n).keys,
    Reachable n (decodeOrder (n-1) key) ∧ orderCode (decodeOrder (n-1) key)=key

theorem reachable_small {n : ℕ} {es : Order} (hn : n≤16) (he : Reachable n es) :
    SmallEndpoints es := by
  intro e hm
  have hb := he.bounded e hm
  omega

theorem reachable_decode {n : ℕ} {es : Order} (hn : n≤16) (he : Reachable n es) :
    decodeOrder (n-1) (orderCode es)=es := by
  have hl : es.length=n-1 := by have := he.length; omega
  rw [← hl]
  exact decodeOrder_code (reachable_small hn he)

theorem witnessCheck_sound {C : ℕ → KeyTree} {n key : ℕ} {w : JoinWitness}
    (hn : n≤16) (hprev : ∀ k, k<n → KeysSound C k)
    (hw : witnessCheck C n key w=true) :
    Reachable n (decodeOrder (n-1) key) ∧ orderCode (decodeOrder (n-1) key)=key := by
  simp only [witnessCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
  obtain ⟨⟨⟨⟨hs,ho⟩,hi⟩,hc⟩,he⟩ := hw
  have hout := (hprev (n-w.size) (by omega) w.outerCode (KeyTree.contains_sound ho)).1
  have hin := (hprev w.size hs.2 w.innerCode (KeyTree.contains_sound hi)).1
  have hcmem : w.cut ∈ cuts (decodeOrder (n-w.size-1) w.outerCode) w.size := by
    obtain ⟨c,hcmem,hceq⟩ := List.any_eq_true.mp hc
    have hceq' := of_decide_eq_true hceq
    simpa only [hceq'] using hcmem
  have hh : Reachable n (witnessOrder n w) :=
    .join hs.1 hs.2 hout hin hcmem w.flipped
  have hdecode : decodeOrder (n-1) key=witnessOrder n w := by
    rw [← he]
    exact reachable_decode hn hh
  rw [hdecode]
  exact ⟨hh,he⟩

/-- Static key trees carry one untrusted recursive derivation per key. -/
inductive WitnessTree where
  | nil
  | node (left : WitnessTree) (key : ℕ) (witness : JoinWitness) (right : WitnessTree)

def WitnessTree.forget : WitnessTree → KeyTree
  | .nil => .nil
  | .node l key _ r => .node l.forget key r.forget

def WitnessTree.checkAll (C : ℕ → KeyTree) (n : ℕ) : WitnessTree → Bool
  | .nil => true
  | .node l key w r => l.checkAll C n && witnessCheck C n key w && r.checkAll C n

theorem WitnessTree.checkAll_sound {C : ℕ → KeyTree} {n : ℕ} {t : WitnessTree}
    (hn : n≤16) (hprev : ∀ k, k<n → KeysSound C k) (h : t.checkAll C n=true) :
    ∀ key∈t.forget.keys,
      Reachable n (decodeOrder (n-1) key) ∧ orderCode (decodeOrder (n-1) key)=key := by
  induction t with
  | nil => simp [forget, KeyTree.keys]
  | node l key w r ihl ihr =>
    simp only [checkAll, Bool.and_eq_true] at h
    obtain ⟨⟨hl,hw⟩,hr⟩ := h
    intro k hk
    simp only [forget, KeyTree.keys, List.mem_append, List.mem_cons] at hk
    rcases hk with hk | rfl | hk
    · exact ihl hl k hk
    · exact witnessCheck_sound hn hprev hw
    · exact ihr hr k hk

/-- Closure checks retain all choices of component sizes, every outer state,
every valid cut, every inner state, and both orientations. -/
def closureAt (C : ℕ → KeyTree) (n size outerCode : ℕ) : Bool :=
  let outer := decodeOrder (n-size-1) outerCode
  (cuts outer size).all fun cut =>
    (C size).all fun innerCode =>
      let inside := decodeOrder (size-1) innerCode
      (C n).contains (orderCode (join outer inside size cut false)) &&
      (C n).contains (orderCode (join outer inside size cut true))

def closureCheck (C : ℕ → KeyTree) (n : ℕ) : Bool :=
  ((List.range n).drop 1).all fun size => (C (n-size)).all (closureAt C n size)

theorem closureCheck_complete {C : ℕ → KeyTree} {n size : ℕ} {outer inside : Order}
    {cut : Cut} (flip : Bool) (hn : n≤16) (hs : 0<size) (hsize : size<n)
    (hout : Reachable (n-size) outer) (hin : Reachable size inside)
    (ho : orderCode outer∈(C (n-size)).keys) (hi : orderCode inside∈(C size).keys)
    (hc : cut∈cuts outer size) (h : closureCheck C n=true) :
    orderCode (join outer inside size cut flip) ∈ (C n).keys := by
  unfold closureCheck at h
  have hsizecheck := List.all_eq_true.mp h size (mem_sizes.mpr ⟨hs,hsize⟩)
  have houtercheck := (KeyTree.all_iff _ _).mp hsizecheck (orderCode outer) ho
  unfold closureAt at houtercheck
  rw [reachable_decode (by omega) hout] at houtercheck
  have hcutcheck := List.all_eq_true.mp houtercheck cut hc
  have hinnercheck := (KeyTree.all_iff _ _).mp hcutcheck (orderCode inside) hi
  rw [reachable_decode (by omega) hin] at hinnercheck
  simp only [Bool.and_eq_true] at hinnercheck
  have hboth := hinnercheck
  cases flip
  · exact KeyTree.contains_sound hboth.1
  · exact KeyTree.contains_sound hboth.2

/-- The finite certificate closes the entire recursive family, rather than
checking only a list of proposed successful orders. -/
theorem complete_from_closure (C : ℕ → KeyTree) (K : ℕ) (hK : K≤16)
    (hbase : 0∈(C 1).keys) (hclosed : ∀ n, 2≤n → n≤K → closureCheck C n=true) :
    ∀ n, n≤K → ∀ es, Reachable n es → orderCode es∈(C n).keys := by
  intro n hn es he
  induction he with
  | singleton => exact hbase
  | @join n size outer inside cut hs hsize hout hin hc flip ihout ihin =>
    exact closureCheck_complete flip (by omega) hs hsize hout hin
      (ihout (by omega)) (ihin (by omega)) hc (hclosed n (by omega) hn)

/-- Exact cardinality of the actual recursive output family follows only after
both inclusion directions and strict-key uniqueness have been certified. -/
theorem reachable_card_of_certificates (C : ℕ → KeyTree) (n : ℕ)
    (hn : n≤16) (hsound : KeysSound C n)
    (hcomplete : ∀ es, Reachable n es → orderCode es∈(C n).keys)
    (hunique : (C n).keys.Nodup) :
    Nat.card { es : Order // Reachable n es } = (C n).size := by
  let f : { key : ℕ // key∈(C n).keys } → { es : Order // Reachable n es } :=
    fun key => ⟨decodeOrder (n-1) key.val,(hsound key.val key.property).1⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      apply Subtype.ext
      have hd : decodeOrder (n-1) a.val=decodeOrder (n-1) b.val := congrArg Subtype.val h
      have hc := congrArg orderCode hd
      simpa only [(hsound a.val a.property).2,(hsound b.val b.property).2] using hc
    · intro es
      refine ⟨⟨orderCode es.val,hcomplete es.val es.property⟩,?_⟩
      apply Subtype.ext
      exact reachable_decode hn es.property
  have h1 := Nat.card_congr (Equiv.ofBijective f hf)
  have h2 := Nat.card_congr (List.Nodup.getEquiv (C n).keys hunique)
  rw [← h1, ← h2]
  simp

end ExactPath.IntervalExperiment
