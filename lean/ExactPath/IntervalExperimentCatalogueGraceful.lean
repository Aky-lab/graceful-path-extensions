import ExactPath.IntervalExperimentCatalogueGraph
import ExactPath.BlockJoinInterval

namespace ExactPath.IntervalExperiment
set_option maxHeartbeats 0

abbrev difference (e : Edge) : ℕ := e.2-e.1

def LengthInjective (es : Order) : Prop :=
  ∀ e ∈ es, ∀ f ∈ es, difference e = difference f → e=f

theorem cuts_good_length {outer : Order} {size : ℕ} {cut : Cut}
    (h : cut ∈ cuts outer size) : cutGood outer size cut.gap = true ∧
      difference cut.bridge = ((flatLengths outer cut.gap).length+1)*size := by
  simp only [cuts, List.mem_flatMap, List.mem_range] at h
  obtain ⟨gap,hgap,h⟩ := h
  split at h
  swap
  · simp at h
  rename_i hgood
  simp only [List.mem_flatMap,List.mem_range,List.mem_map] at h
  obtain ⟨j,hj,e,he,hcut⟩ := h
  cases hcut
  simp only [bridgeCandidates,List.mem_map,List.mem_filter,decide_eq_true_eq] at he
  obtain ⟨q,⟨hq,hbound⟩,rfl⟩ := he
  dsimp only at *
  refine ⟨hgood,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  dsimp [orientEdge,difference]
  rcases hq with rfl | rfl <;> omega

@[simp] theorem mem_flatLengths {outer : Order} {gap d : ℕ} :
    d ∈ flatLengths outer gap ↔ ∃ e ∈ outer, crosses e gap = false ∧ difference e=d := by
  unfold flatLengths
  rw [(List.perm_insertionSort (· ≤ ·) _).mem_iff]
  simp only [List.mem_map,List.mem_filter,Bool.not_eq_true]
  constructor
  · rintro ⟨e,⟨he,hc⟩,hd⟩
    exact ⟨e,he,by cases h : crosses e gap <;> simp_all,hd⟩
  · rintro ⟨e,he,hc,hd⟩
    exact ⟨e,⟨he,by simp [hc]⟩,hd⟩

theorem cutGood_prefix {outer : Order} {size gap d : ℕ}
    (h : cutGood outer size gap = true) :
    d ∈ flatLengths outer gap ↔ IntervalPalette.InPrefix size (flatLengths outer gap).length d := by
  have hh : flatLengths outer gap =
      (List.range (flatLengths outer gap).length).map (fun i => (i+1)*size) := by
    simpa only [cutGood,beq_iff_eq] using h
  rw [hh]
  simp only [List.length_map,List.length_range]
  change d ∈ (List.range (flatLengths outer gap).length).map (fun i => (i+1)*size) ↔ _
  simp only [List.mem_map,List.mem_range,IntervalPalette.InPrefix]
  constructor
  · rintro ⟨i,hi,hd⟩
    exact ⟨i+1,by omega,by omega,hd.symm⟩
  · rintro ⟨i,hi,hit,hd⟩
    exact ⟨i-1,by omega,by simpa [Nat.sub_add_cancel hi] using hd.symm⟩

theorem crossing_prefix {outer : Order} {size gap : ℕ} (hi : LengthInjective outer)
    (hg : cutGood outer size gap = true) {e : Edge} (he : e∈outer) :
    crosses e gap = false ↔
      IntervalPalette.InPrefix size (flatLengths outer gap).length (difference e) := by
  rw [← cutGood_prefix hg,mem_flatLengths]
  constructor
  · intro h
    exact ⟨e,he,h,rfl⟩
  · rintro ⟨f,hf,hc,hd⟩
    have : f=e := hi f hf e he hd
    simpa [this] using hc

theorem raised_difference {e : Edge} (he : e.1<e.2) (size gap : ℕ) :
    difference (raiseRank size gap e.1,raiseRank size gap e.2) =
      if crosses e gap then difference e+size else difference e := by
  simp only [difference,raiseRank,crosses,decide_eq_true_eq]
  split_ifs <;> omega

theorem placeInner_difference {inside : Order} {size : ℕ} (hb : Bounded size inside)
    (gap : ℕ) (flip : Bool) :
    ∀ e ∈ placeInner inside size gap flip,
      ∃ a ∈ inside, difference e = difference a := by
  intro e he
  cases flip <;> simp only [placeInner,Bool.false_eq_true,↓reduceIte,List.mem_map] at he
  · obtain ⟨a,ha,rfl⟩ := he
    exact ⟨a,ha,by dsimp [difference]; omega⟩
  · obtain ⟨a,ha,rfl⟩ := he
    have := hb a ha
    exact ⟨a,ha,by dsimp [difference]; omega⟩

theorem placeInner_lengthInjective {inside : Order} {size : ℕ} (hb : Bounded size inside)
    (hi : LengthInjective inside) (gap : ℕ) (flip : Bool) :
    LengthInjective (placeInner inside size gap flip) := by
  intro e he f hf h
  cases flip <;> simp only [placeInner,Bool.false_eq_true,↓reduceIte,List.mem_map] at he hf
  · obtain ⟨a,ha,rfl⟩ := he
    obtain ⟨b,hb',rfl⟩ := hf
    have hab : a=b := hi a ha b hb' (by dsimp [difference] at h ⊢; omega)
    subst b
    rfl
  · obtain ⟨a,ha,rfl⟩ := he
    obtain ⟨b,hb',rfl⟩ := hf
    have ha' := hb a ha
    have hb'':= hb b hb'
    have hab : a=b := hi a ha b hb' (by dsimp [difference] at h ⊢; omega)
    subst b
    rfl

theorem normalize_lengthInjective {es : Order} {n : ℕ} (hb : Bounded n es)
    (hl : es.length+1=n) (hi : LengthInjective es) : LengthInjective (normalize es) := by
  have hmap : es.map orientEdge = es := by
    conv_rhs => rw [← List.map_id es]
    apply List.map_congr_left
    intro e he
    have := (hb e he).1.le
    simp [orientEdge,min_eq_left this,max_eq_right this]
  unfold normalize
  dsimp only
  rw [hmap]
  split
  · intro e he f hf h
    exact hi e ((sortEdges_mem _ _).mp he) f ((sortEdges_mem _ _).mp hf) h
  · intro e he f hf h
    have he' := (sortEdges_mem _ _).mp he
    have hf' := (sortEdges_mem _ _).mp hf
    simp only [reflectEdges,List.mem_map] at he' hf'
    obtain ⟨a,ha,rfl⟩ := he'
    obtain ⟨b,hb',rfl⟩ := hf'
    have ha' := (sortEdges_mem _ _).mp ha
    have hb'' := (sortEdges_mem _ _).mp hb'
    have ba := hb a ha'
    have bb := hb b hb''
    have hab : a=b := hi a ha' b hb'' (by dsimp [difference] at h ⊢; omega)
    subst b
    rfl

theorem join_lengthInjective {n size : ℕ} {outer inside : Order} {cut : Cut}
    (hs : 0<size) (hn : size<n) (hol : outer.length+1=n-size) (hil : inside.length+1=size)
    (hob : Bounded (n-size) outer) (hib : Bounded size inside)
    (hon : outer.Nodup) (hin : inside.Nodup)
    (hoi : LengthInjective outer) (hii : LengthInjective inside)
    (hc : cut∈cuts outer size) (flip : Bool) :
    LengthInjective (join outer inside size cut flip) := by
  obtain ⟨hgood,hbridge⟩ := cuts_good_length hc
  let t := (flatLengths outer cut.gap).length
  let cross : ℕ → Bool := fun d => decide (d ∉ flatLengths outer cut.gap)
  have hp : ∀ d, 1≤d → d≤outer.length →
      (cross d=false ↔ IntervalPalette.InPrefix size t d) := by
    intro d _ _
    simp only [cross,decide_eq_false_iff_not,not_not]
    exact cutGood_prefix hgood
  have hx : ∀ e∈outer, crosses e cut.gap = cross (difference e) := by
    intro e he
    have h := crossing_prefix hoi hgood he
    have h' := cutGood_prefix (d:=difference e) hgood
    cases h1 : crosses e cut.gap <;> cases h2 : cross (difference e) <;> try rfl
    · have hmem := h'.mpr (h.mp h1)
      simp [cross,hmem] at h2
    · have hmem : difference e ∈ flatLengths outer cut.gap := by
        simpa only [cross,decide_eq_false_iff_not,not_not] using h2
      have := h.mpr (h'.mp hmem)
      simp [h1] at this
  have hbounds : ∀ e∈outer, 1≤difference e ∧ difference e≤outer.length := by
    intro e he
    have := hob e he
    dsimp [difference]
    omega
  have hshift : ∀ e∈outer,
      difference (raiseRank size cut.gap e.1,raiseRank size cut.gap e.2) =
        IntervalPalette.shift size cross (difference e) := by
    intro e he
    rw [raised_difference (hob e he).1,hx e he]
    rfl
  have hro : LengthInjective (raised outer size cut.gap) := by
    intro e he f hf h
    simp only [raised,List.mem_map] at he hf
    obtain ⟨a,ha,rfl⟩ := he
    obtain ⟨b,hb,rfl⟩ := hf
    rw [hshift a ha,hshift b hb] at h
    have hd := IntervalPalette.shift_injective_of_prefix size outer.length t cross hp
      (hbounds a ha).1 (hbounds a ha).2 (hbounds b hb).1 (hbounds b hb).2 h
    rw [hoi a ha b hb hd]
  have hroBounds : ∀ e∈raised outer size cut.gap,
      size≤difference e ∧ difference e≠difference cut.bridge := by
    intro e he
    simp only [raised,List.mem_map] at he
    obtain ⟨a,ha,rfl⟩ := he
    rw [hshift a ha,hbridge]
    exact ⟨IntervalPalette.shift_lower_of_prefix size outer.length t cross hp
        (hbounds a ha).1 (hbounds a ha).2,
      IntervalPalette.shift_ne_missing size outer.length t cross hs hp
        (hbounds a ha).1 (hbounds a ha).2⟩
  have hri := placeInner_lengthInjective hib hii cut.gap flip
  have hriBounds : ∀ e∈placeInner inside size cut.gap flip, difference e<size := by
    intro e he
    have := placeInner_bounds hib cut.gap flip e he
    dsimp [difference]
    omega
  have hbr : size≤difference cut.bridge := by
    rw [hbridge]
    nlinarith
  have hraw : LengthInjective (rawJoin outer inside size cut flip) := by
    intro e he f hf hd
    simp only [rawJoin,List.mem_append,List.mem_singleton] at he hf
    rcases he with (he | rfl) | he <;> rcases hf with (hf | rfl) | hf
    · exact hro e he f hf hd
    · exact False.elim ((hroBounds e he).2 hd)
    · have := (hroBounds e he).1
      have := hriBounds f hf
      omega
    · exact False.elim ((hroBounds f hf).2 hd.symm)
    · rfl
    · have := hriBounds f hf
      omega
    · have := hriBounds e he
      have := (hroBounds f hf).1
      omega
    · have := hriBounds e he
      omega
    · exact hri e he f hf hd
  apply normalize_lengthInjective
  · exact (join_raw_invariants hs hn hol hil hob hib hon hin hc flip).1
  · cases flip <;> simp [raised,placeInner] <;> omega
  · exact hraw

/-- The literal rank differences of every recursively produced state are unique. -/
theorem Reachable.lengthInjective {n : ℕ} {es : Order} (h : Reachable n es) :
    LengthInjective es := by
  induction h with
  | singleton => simp [LengthInjective]
  | @join n size outer inside cut hs hn hout hin hc flip iho ihi =>
    exact join_lengthInjective hs hn hout.length.2 hin.length.2 hout.bounded hin.bounded
      hout.nodup hin.nodup iho ihi hc flip

@[simp] theorem listedEdge_length {n : ℕ} {es : Order} (hb : Bounded n es)
    (e : {e // e∈es}) :
    edgeLength (fun v : Fin n => v.val) (listedEdge hb e).val = difference e.val := by
  have h := (hb e.val e.property).1.le
  simp only [listedEdge,edgeLength_mk,Nat.dist_eq_sub_of_le h]

/-- The given rank numbering is graceful; this does not choose an unrelated labeling. -/
theorem Reachable.literalRankGraceful {n : ℕ} {es : Order} (h : Reachable n es) :
    ∃ f : GracefulLabeling (rankGraph n es) es.length,
      ∀ v, (f.label v).val = v.val := by
  let label : Fin n ≃ Fin (es.length+1) := finCongr h.length.2.symm
  have hc : Nat.card (rankGraph n es).edgeSet = es.length :=
    rankGraph_card_edges h.bounded h.nodup
  have hi : Function.Injective
      (fun e : (rankGraph n es).edgeSet => edgeLength (fun v => (label v).val) e.val) := by
    intro e f hef
    obtain ⟨e,rfl⟩ := (listedEdgeEquiv h.bounded).surjective e
    obtain ⟨f,rfl⟩ := (listedEdgeEquiv h.bounded).surjective f
    have heq : difference e.val = difference f.val := by
      change edgeLength (fun v : Fin n => v.val) (listedEdge h.bounded e).val =
        edgeLength (fun v : Fin n => v.val) (listedEdge h.bounded f).val at hef
      simpa only [listedEdge_length] using hef
    have heq' : e=f := Subtype.ext (h.lengthInjective e.val e.property f.val f.property heq)
    rw [heq']
  obtain ⟨f,hf⟩ := (isGracefulOrder_iff_length_injective label hc).mpr hi
  exact ⟨f,by intro v; rw [hf]; rfl⟩

/-- Graph-level gracefulness follows for every state of the exact recursive procedure. -/
theorem Reachable.graceful {n : ℕ} {es : Order} (h : Reachable n es) :
    Graceful (rankGraph n es) := by
  obtain ⟨f,_⟩ := h.literalRankGraceful
  exact ⟨es.length,⟨f⟩⟩

end ExactPath.IntervalExperiment
