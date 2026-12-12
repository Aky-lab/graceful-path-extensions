import ExactPath.EulerLineCriterionSupport
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find

/-!
# Exact Euler existence for finite edge-indexed multigraphs and insertion bins

The sufficiency proof constructs a longest edge-simple walk. Endpoint parity
forces its endpoint. If an unused edge touches the walk, a longest residual
trail is closed because every residual degree is even; splicing it contradicts
maximality. Connectivity then forces every edge ID to have been used.

This establishes both directions of the Euler criterion rather than assuming
an Euler-existence theorem. Its line specialization is stated using consecutive
occupied bins, an incident prescribed start, and adjacent-bin multiplicities.
The empty instance and arbitrary parallel request multiplicities are included.
-/

namespace ExactPath.EulerState.EdgeIndexedGraph
universe u v
variable {V : Type v} {E : Type u} [DecidableEq V] [DecidableEq E]

def degreeSet (G : EdgeIndexedGraph V E) (s : Finset E) (v : V) : ℕ :=
  ∑ e ∈ s, G.incidenceCount e v

lemma degreeSet_list (G : EdgeIndexedGraph V E) {es : List E} (hn : es.Nodup) (v : V) :
    G.degreeSet es.toFinset v = G.degreeAlong es v := by
  unfold degreeSet degreeAlong
  exact List.sum_toFinset _ hn

lemma degreeSet_subtract (G : EdgeIndexedGraph V E) {s : Finset E} {es : List E}
    (hn : es.Nodup) (hs : ∀ e ∈ es, e ∈ s) (v : V) :
    G.degreeSet (s \ es.toFinset) v + G.degreeAlong es v = G.degreeSet s v := by
  rw [← degreeSet_list G hn]
  exact Finset.sum_sdiff (fun e he => hs e (List.mem_toFinset.1 he))

omit [DecidableEq V] in
/-- A longest edge-simple walk exists in every finite set of available IDs. -/
lemma exists_longest (G : EdgeIndexedGraph V E) (s : Finset E) (a : V) :
    ∃ es z, G.Walk a es z ∧ es.Nodup ∧ (∀ e ∈ es, e ∈ s) ∧
      ∀ fs w, G.Walk a fs w → fs.Nodup → (∀ e ∈ fs, e ∈ s) → fs.length ≤ es.length := by
  classical
  let P (n : ℕ) := ∃ es z, G.Walk a es z ∧ es.Nodup ∧ (∀ e ∈ es, e ∈ s) ∧ es.length = n
  have hzero : P 0 := ⟨[], a, .nil _, List.nodup_nil, by simp, rfl⟩
  obtain ⟨es, z, hw, hn, hs, hl⟩ := Nat.findGreatest_spec (Nat.zero_le s.card) hzero
  refine ⟨es, z, hw, hn, hs, ?_⟩
  intro fs w hfw hfn hfs
  have hbound : fs.length ≤ s.card := by
    rw [← List.toFinset_card_of_nodup hfn]
    exact Finset.card_le_card (fun e he => hfs e (List.mem_toFinset.1 he))
  rw [hl]
  exact Nat.le_findGreatest hbound ⟨fs, w, hfw, hfn, hfs, rfl⟩

omit [DecidableEq V] in
lemma longest_saturated {G : EdgeIndexedGraph V E} {s : Finset E} {a z : V}
    {es : List E} (hw : G.Walk a es z) (hn : es.Nodup)
    (hs : ∀ e ∈ es, e ∈ s)
    (hm : ∀ fs w, G.Walk a fs w → fs.Nodup → (∀ e ∈ fs, e ∈ s) → fs.length ≤ es.length)
    (e : E) (he : e ∈ s) (hz : z = G.first e ∨ z = G.second e) : e ∈ es := by
  by_contra hne
  obtain ⟨w, ha⟩ : ∃ w, G.Adj e z w := by
    rcases hz with h | h
    · exact ⟨G.second e, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨G.first e, Or.inr ⟨h, rfl⟩⟩
  have hw' := hw.append (.cons ha (.nil w))
  have hn' : (es ++ [e]).Nodup := by
    apply List.nodup_append.2
    refine ⟨hn, by simp, ?_⟩
    intro f hf g hg hfg
    have : g = e := List.mem_singleton.1 hg
    subst g
    subst f
    exact hne hf
  have hs' : ∀ f ∈ es ++ [e], f ∈ s := by
    intro f hf
    rcases List.mem_append.1 hf with hf | hf
    · exact hs f hf
    · simpa using (List.mem_singleton.1 hf ▸ he)
  have := hm _ _ hw' hn' hs'
  simp at this

lemma degreeSet_eq_at_saturated {G : EdgeIndexedGraph V E} {s : Finset E}
    {es : List E} (hn : es.Nodup) (hs : ∀ e ∈ es, e ∈ s) (z : V)
    (hsat : ∀ e ∈ s, z = G.first e ∨ z = G.second e → e ∈ es) :
    G.degreeSet s z = G.degreeAlong es z := by
  rw [← degreeSet_list G hn]
  apply Eq.symm
  apply Finset.sum_subset (fun e he => hs e (List.mem_toFinset.1 he))
  intro e he hne
  have hh : ¬(z = G.first e ∨ z = G.second e) := by
    intro h
    exact hne (List.mem_toFinset.2 (hsat e he h))
  simp only [not_or] at hh
  simp [incidenceCount, hh.1, hh.2]

/-- In an even available multigraph, a longest trail returns to its start. -/
lemma longest_closed_of_even {G : EdgeIndexedGraph V E} {s : Finset E} {a z : V}
    {es : List E} (hw : G.Walk a es z) (hn : es.Nodup) (hs : ∀ e ∈ es, e ∈ s)
    (hm : ∀ fs w, G.Walk a fs w → fs.Nodup → (∀ e ∈ fs, e ∈ s) → fs.length ≤ es.length)
    (heven : ∀ v, G.degreeSet s v % 2 = 0) : z = a := by
  have hd := degreeSet_eq_at_saturated hn hs z (longest_saturated hw hn hs hm)
  have hp := hw.degreeAlong_mod_two z
  rw [← hd, heven] at hp
  by_contra h
  simp [h] at hp


lemma longest_endpoint {G : EdgeIndexedGraph V E} {s : Finset E} {a z t : V}
    {es : List E} (hw : G.Walk a es z) (hn : es.Nodup) (hs : ∀ e ∈ es, e ∈ s)
    (hm : ∀ fs w, G.Walk a fs w → fs.Nodup → (∀ e ∈ fs, e ∈ s) → fs.length ≤ es.length)
    (hp : ∀ v, G.degreeSet s v % 2 =
      ((if v = a then 1 else 0) + (if v = t then 1 else 0)) % 2) : z = t := by
  have hd := degreeSet_eq_at_saturated hn hs z (longest_saturated hw hn hs hm)
  have hh := hw.degreeAlong_mod_two z
  rw [← hd, hp] at hh
  by_contra hzt
  by_cases hza : z = a <;> simp_all

/-- The vertices at which a closed excursion can be spliced into a walk. -/
def Touched (G : EdgeIndexedGraph V E) (a : V) (es : List E) (v : V) : Prop :=
  v = a ∨ ∃ e ∈ es, v = G.first e ∨ v = G.second e

omit [DecidableEq V] [DecidableEq E] in
lemma Walk.touched_end {G : EdgeIndexedGraph V E} {a z : V} {es : List E}
    (hw : G.Walk a es z) : G.Touched a es z := by
  induction hw with
  | nil => exact Or.inl rfl
  | @cons a m z e es ha hw ih =>
    rcases ih with h | ⟨f, hf, hz⟩
    · subst z
      refine Or.inr ⟨e, by simp, ?_⟩
      rcases ha with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inr h₂
      · exact Or.inl h₂
    · exact Or.inr ⟨f, List.mem_cons_of_mem _ hf, hz⟩

omit [DecidableEq V] [DecidableEq E] in
lemma Walk.split_at_touched {G : EdgeIndexedGraph V E} {a z v : V} {es : List E}
    (hw : G.Walk a es z) (hv : G.Touched a es v) :
    ∃ before after, es = before ++ after ∧ G.Walk a before v ∧ G.Walk v after z := by
  rcases hv with rfl | ⟨e, he, hv⟩
  · exact ⟨[], es, rfl, .nil _, hw⟩
  · exact hw.split_at_incident e he hv

omit [DecidableEq V] [DecidableEq E] in
lemma reachable_touched_of_saturated {G : EdgeIndexedGraph V E} {a z : V} {es : List E}
    (hsat : ∀ v, G.Touched a es v → ∀ e,
      v = G.first e ∨ v = G.second e → e ∈ es)
    (hr : G.Reachable a z) : G.Touched a es z := by
  obtain ⟨fs, hw⟩ := hr
  have go : ∀ {v w fs}, G.Walk v fs w → G.Touched a es v → G.Touched a es w := by
    intro v w fs hw
    induction hw with
    | nil => exact id
    | @cons v m w e fs ha hw ih =>
      intro hv
      have hvi : v = G.first e ∨ v = G.second e := by
        rcases ha with h | h
        · exact Or.inl h.1
        · exact Or.inr h.1
      apply ih
      refine Or.inr ⟨e, hsat v hv e hvi, ?_⟩
      rcases ha with h | h
      · exact Or.inr h.2
      · exact Or.inl h.2
  exact go hw (Or.inl rfl)


/-- Finite edge-ID Euler sufficiency, proved by longest trails and splicing.
Parallel edges and loops retain their original identifiers throughout. -/
theorem exists_euler_of_connected_parity [Fintype E] (G : EdgeIndexedGraph V E)
    (a t : V)
    (hc : ∀ e, G.Reachable a (G.first e) ∧ G.Reachable a (G.second e))
    (hp : ∀ v, G.degree v % 2 =
      ((if v = a then 1 else 0) + (if v = t then 1 else 0)) % 2) :
    ∃ es, G.IsEulerTrail a es t := by
  classical
  obtain ⟨es, z, hw, hn, hs, hm⟩ := exists_longest G Finset.univ a
  have hzt : z = t := longest_endpoint hw hn hs hm hp
  subst z
  have hres : ∀ v, G.degreeSet (Finset.univ \ es.toFinset) v % 2 = 0 := by
    intro v
    have hd := degreeSet_subtract G hn hs v
    have hwalk := hw.degreeAlong_mod_two v
    have hgraph := hp v
    change _ = G.degree v at hd
    have hmod := congrArg (fun n => n % 2) hd
    dsimp only at hmod
    rw [Nat.add_mod, hwalk, hgraph] at hmod
    omega
  have hsat : ∀ v, G.Touched a es v → ∀ e,
      v = G.first e ∨ v = G.second e → e ∈ es := by
    intro v hv e he
    by_contra hmissing
    obtain ⟨fs, w, hfw, hfn, hfs, hfm⟩ :=
      exists_longest G (Finset.univ \ es.toFinset) v
    have hwv : w = v := longest_closed_of_even hfw hfn hfs hfm hres
    subst w
    have hem : e ∈ Finset.univ \ es.toFinset := by simp [hmissing]
    have hefs : e ∈ fs := longest_saturated hfw hfn hfs hfm e hem he
    have hpos : 0 < fs.length := List.length_pos_of_mem hefs
    obtain ⟨before, after, hes, hbefore, hafter⟩ := hw.split_at_touched hv
    have hnd : (es ++ fs).Nodup := by
      apply List.nodup_append.2
      refine ⟨hn, hfn, ?_⟩
      intro i hi j hj hij
      subst j
      have := hfs i hj
      simp [hi] at this
    have hperm : (before ++ fs ++ after).Perm (es ++ fs) := by
      rw [hes]
      simpa [List.append_assoc] using
        (List.perm_append_comm (l₁ := fs) (l₂ := after)).append_left before
    have hnew := (hbefore.append hfw).append hafter
    have hlen := hm _ _ hnew (hperm.nodup_iff.2 hnd) (by simp)
    simp only [List.length_append] at hlen
    have hlength := congrArg List.length hes
    simp only [List.length_append] at hlength
    omega
  refine ⟨es, hw, hn, ?_⟩
  intro e
  have hv := reachable_touched_of_saturated hsat (hc e).1
  exact hsat _ hv e (Or.inl rfl)

/-- Exact Euler criterion for a prescribed pair of endpoints, including the
empty instance. Connectivity is required only for nonisolated vertices. -/
theorem exists_euler_iff_connected_parity [Fintype E] (G : EdgeIndexedGraph V E)
    (a t : V) :
    (∃ es, G.IsEulerTrail a es t) ↔
      (∀ e, G.Reachable a (G.first e) ∧ G.Reachable a (G.second e)) ∧
      (∀ v, G.degree v % 2 =
        ((if v = a then 1 else 0) + (if v = t then 1 else 0)) % 2) := by
  constructor
  · rintro ⟨es, he⟩
    exact ⟨he.reaches_edge_ends, he.degree_mod_two⟩
  · rintro ⟨hc, hp⟩
    exact exists_euler_of_connected_parity G a t hc hp

end ExactPath.EulerState.EdgeIndexedGraph

namespace ExactPath.EulerState.EdgeIndexedGraph
universe u v
variable {V : Type v} {E : Type u} [DecidableEq V] [DecidableEq E] [Fintype E]

/-- A circuit exists exactly when the edge support is reachable from the
prescribed start and every degree is even. The zero-edge circuit is allowed. -/
theorem exists_euler_circuit_iff (G : EdgeIndexedGraph V E) (a : V) :
    (∃ es, G.IsEulerTrail a es a) ↔
      (∀ e, G.Reachable a (G.first e) ∧ G.Reachable a (G.second e)) ∧
      (∀ v, Even (G.degree v)) := by
  rw [exists_euler_iff_connected_parity]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro v
  rw [Nat.even_iff]
  by_cases h : v = a <;> simp [h]

/-- An open trail exists exactly when its distinct prescribed endpoints are
the only odd-degree vertices and its nonisolated support is connected to its start. -/
theorem exists_euler_open_iff (G : EdgeIndexedGraph V E) (a t : V) (hat : a ≠ t) :
    (∃ es, G.IsEulerTrail a es t) ↔
      (∀ e, G.Reachable a (G.first e) ∧ G.Reachable a (G.second e)) ∧
      (∀ v, Odd (G.degree v) ↔ v = a ∨ v = t) := by
  constructor
  · rintro ⟨es, he⟩
    exact ⟨he.reaches_edge_ends, he.odd_degree_iff hat⟩
  · rintro ⟨hc, ho⟩
    apply exists_euler_of_connected_parity G a t hc
    intro v
    have hv := ho v
    rw [Nat.odd_iff] at hv
    by_cases hva : v = a <;> by_cases hvt : v = t <;>
      simp_all

/-- The familiar zero-or-two-odd-vertices test, with a prescribed start.
In the open case the start must be one of the two odd vertices. -/
theorem exists_euler_from_iff (G : EdgeIndexedGraph V E) (a : V) :
    (∃ es t, G.IsEulerTrail a es t) ↔
      (∀ e, G.Reachable a (G.first e) ∧ G.Reachable a (G.second e)) ∧
      ((∀ v, Even (G.degree v)) ∨
        ∃ t, a ≠ t ∧ ∀ v, Odd (G.degree v) ↔ v = a ∨ v = t) := by
  constructor
  · rintro ⟨es, t, he⟩
    refine ⟨he.reaches_edge_ends, ?_⟩
    by_cases h : a = t
    · subst t
      exact Or.inl he.even_degree_of_closed
    · exact Or.inr ⟨t, h, he.odd_degree_iff h⟩
  · rintro ⟨hc, he | ⟨t, hat, ho⟩⟩
    · obtain ⟨es, hes⟩ := (exists_euler_circuit_iff G a).2 ⟨hc, he⟩
      exact ⟨es, a, hes⟩
    · obtain ⟨es, hes⟩ := (exists_euler_open_iff G a t hat).2 ⟨hc, ho⟩
      exact ⟨es, t, hes⟩

end ExactPath.EulerState.EdgeIndexedGraph

namespace ExactPath.EulerState
universe u

/-- The full support-and-degree test for arbitrary finite insertion requests.
No positivity, even multiplicity, consecutive-rank, or nonempty assumption is
imposed. A missing bin is allowed exactly when it does not disconnect support.
Every request is retained as its own edge ID. -/
theorem exists_complete_history_iff_connected_odd {ι : Type u} [Fintype ι]
    {b : ℤ} (hb : 0 < b) (l₀ : ℤ) (x : ι → ℤ) :
    (∃ is z, IsCompleteHistory b x l₀ is z) ↔
      (∀ i, (requestGraph b l₀ x).Reachable 0 (bin b l₀ (x i)) ∧
        (requestGraph b l₀ x).Reachable 0 (bin b l₀ (x i) - 1)) ∧
      ((∀ v, Even ((requestGraph b l₀ x).degree v)) ∨
        ∃ t, (0 : ℤ) ≠ t ∧ ∀ v,
          Odd ((requestGraph b l₀ x).degree v) ↔ v = 0 ∨ v = t) := by
  classical
  rw [exists_complete_history_iff_euler_trail hb]
  exact EdgeIndexedGraph.exists_euler_from_iff _ _

/-- The endpoint-specific version, at arbitrary integer states. -/
theorem exists_complete_history_iff_connected_parity {ι : Type u} [Fintype ι]
    {b : ℤ} (hb : 0 < b) (l₀ : ℤ) (x : ι → ℤ) (a t : ℤ) :
    (∃ is, IsCompleteHistory b x (position b l₀ a) is (position b l₀ t)) ↔
      (∀ i, (requestGraph b l₀ x).Reachable a (bin b l₀ (x i)) ∧
        (requestGraph b l₀ x).Reachable a (bin b l₀ (x i) - 1)) ∧
      (∀ v, (requestGraph b l₀ x).degree v % 2 =
        ((if v = a then 1 else 0) + (if v = t then 1 else 0)) % 2) := by
  classical
  simp_rw [complete_history_iff_euler_trail hb l₀ x]
  exact EdgeIndexedGraph.exists_euler_iff_connected_parity _ _ _

end ExactPath.EulerState

namespace ExactPath.EulerState
universe u

/-- Exact finite line-multigraph test stated entirely in terms of occupied bins
and their multiplicities. The chosen start must touch the support unless the
edge-ID type is empty. The endpoint parity equation handles the empty case too. -/
theorem line_euler_iff_support_multiplicity {E : Type u} [Fintype E]
    (q : E → ℤ) (a t : ℤ) :
    (∃ es, (lineGraph q).IsEulerTrail a es t) ↔
      (IsEmpty E ∨ (ConsecutiveBins q ∧ ∃ e, a = q e ∨ a = q e - 1)) ∧
      (∀ v, (multiplicity q v + multiplicity q (v + 1)) % 2 =
        ((if v = a then 1 else 0) + (if v = t then 1 else 0)) % 2) := by
  classical
  rw [EdgeIndexedGraph.exists_euler_iff_connected_parity]
  change (∀ e, (lineGraph q).Reachable a (q e) ∧
    (lineGraph q).Reachable a (q e - 1)) ∧ _ ↔ _
  rw [line_connected_iff]
  simp_rw [lineGraph_degree]

/-- A complete arbitrary-start line Euler criterion, with the empty case
explicit and with the usual circuit/open-trail alternatives. -/
theorem line_euler_from_iff_support_multiplicity {E : Type u} [Fintype E]
    (q : E → ℤ) (a : ℤ) :
    (∃ es t, (lineGraph q).IsEulerTrail a es t) ↔
      IsEmpty E ∨
        (ConsecutiveBins q ∧ (∃ e, a = q e ∨ a = q e - 1) ∧
          ((∀ v, Even (multiplicity q v + multiplicity q (v + 1))) ∨
            ∃ t, a ≠ t ∧ ∀ v,
              Odd (multiplicity q v + multiplicity q (v + 1)) ↔ v = a ∨ v = t)) := by
  classical
  constructor
  · intro h
    obtain ⟨hc, hp⟩ := (EdgeIndexedGraph.exists_euler_from_iff _ _).1 h
    change ∀ e, (lineGraph q).Reachable a (q e) ∧
      (lineGraph q).Reachable a (q e - 1) at hc
    rcases (line_connected_iff q a).1 hc with he | ⟨hcon, hroot⟩
    · exact Or.inl he
    · exact Or.inr ⟨hcon, hroot, by simpa only [lineGraph_degree] using hp⟩
  · rintro (he | ⟨hcon, hroot, hp⟩)
    · exact ⟨[], a, .nil _, List.nodup_nil, fun e => (he.false e).elim⟩
    · apply (EdgeIndexedGraph.exists_euler_from_iff _ _).2
      refine ⟨(line_connected_iff q a).2 (Or.inr ⟨hcon, hroot⟩), ?_⟩
      simpa only [lineGraph_degree] using hp

/-- Exact numerical insertion-history test for arbitrary subsets and odd or
even request counts. This has no Euler-existence hypothesis: the underlying
Euler walk is constructed by the finite-edge sufficiency proof above. -/
theorem complete_history_iff_support_multiplicity {ι : Type u} [Fintype ι]
    {b : ℤ} (hb : 0 < b) (l₀ : ℤ) (x : ι → ℤ) :
    (∃ is z, IsCompleteHistory b x l₀ is z) ↔
      IsEmpty ι ∨
        (ConsecutiveBins (fun i => bin b l₀ (x i)) ∧
          (∃ i, bin b l₀ (x i) = 0 ∨ bin b l₀ (x i) = 1) ∧
          ((∀ v, Even (multiplicity (fun i => bin b l₀ (x i)) v +
            multiplicity (fun i => bin b l₀ (x i)) (v + 1))) ∨
            ∃ t, (0 : ℤ) ≠ t ∧ ∀ v,
              Odd (multiplicity (fun i => bin b l₀ (x i)) v +
                multiplicity (fun i => bin b l₀ (x i)) (v + 1)) ↔ v = 0 ∨ v = t)) := by
  classical
  rw [exists_complete_history_iff_euler_trail hb]
  change (∃ is t, (lineGraph (fun i => bin b l₀ (x i))).IsEulerTrail 0 is t) ↔ _
  rw [line_euler_from_iff_support_multiplicity]
  have hroot : (∃ i, (0 : ℤ) = bin b l₀ (x i) ∨ 0 = bin b l₀ (x i) - 1) ↔
      ∃ i, bin b l₀ (x i) = 0 ∨ bin b l₀ (x i) = 1 := by
    apply exists_congr
    intro i
    omega
  rw [hroot]

end ExactPath.EulerState
