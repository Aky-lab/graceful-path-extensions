import ExactPath.FiniteReportDepthData
import ExactPath.FiniteReportSourceSoundness
import ExactPath.RootedTreeInduction
import Mathlib.Order.Fin.Tuple
import ExactPath.IntervalExperimentCatalogueGraceful
import ExactPath.NestedDepthHistorySort

/-! Literal rank deletion is an induced-graph deletion. The retained labels are
compressed monotonically, rather than replaced by an arbitrary graceful order. -/
namespace ExactPath.NestedDepth
open scoped Classical
open FiniteReport
open scoped Classical
set_option maxHeartbeats 0

instance sourceGraph_decidable (n : ℕ) (es : DepthOrder) : DecidableRel (sourceGraph n es).Adj :=
  fun x y => inferInstanceAs (Decidable (x≠y ∧ ((x.val,y.val)∈es ∨ (y.val,x.val)∈es)))

/-- Compress ranks strictly above the removed rank. -/
def compress (h a : ℕ) : ℕ := a - if h < a then 1 else 0
/-- The increasing inverse, on the remaining rank set. -/
def expand (h a : ℕ) : ℕ := a + if h ≤ a then 1 else 0

@[simp] theorem compress_expand (h a : ℕ) : compress h (expand h a)=a := by
  unfold compress expand
  split_ifs <;> omega

@[simp] theorem expand_compress (h a : ℕ) (ha : a≠h) :
    expand h (compress h a)=a := by
  unfold compress expand
  split_ifs <;> omega

theorem expand_ne (h a : ℕ) : expand h a≠h := by
  unfold expand
  split_ifs <;> omega

theorem expand_injective (h : ℕ) : Function.Injective (expand h) := by
  intro a b hab
  simpa using congrArg (compress h) hab

theorem compress_lt_compress {h a b : ℕ} (ha : a≠h) (hb : b≠h) :
    compress h a < compress h b ↔ a<b := by
  unfold compress
  split_ifs <;> omega

/-- The edge-list operation keeps exactly the old edges away from the hole. -/
theorem erase_pair (es : DepthOrder) (h x y : ℕ) :
    (x,y)∈eraseVertex es h ↔ (expand h x,expand h y)∈es := by
  simp only [eraseVertex,List.mem_map,List.mem_filter,Bool.and_eq_true,
    bne_iff_ne]
  constructor
  · rintro ⟨e,⟨he,he1,he2⟩,heq⟩
    have hx : compress h e.1=x := congrArg Prod.fst heq
    have hy : compress h e.2=y := congrArg Prod.snd heq
    have hxe : expand h x=e.1 := by rw [←hx,expand_compress h e.1 he1]
    have hye : expand h y=e.2 := by rw [←hy,expand_compress h e.2 he2]
    simpa only [hxe,hye] using he
  · intro he
    refine ⟨(expand h x,expand h y),⟨he,expand_ne h x,expand_ne h y⟩,?_⟩
    exact Prod.ext (compress_expand h x) (compress_expand h y)

@[simp] theorem succAbove_val {n : ℕ} (h : Fin (n+1)) (x : Fin n) :
    (h.succAbove x).val=expand h.val x.val := by
  unfold Fin.succAbove expand
  split_ifs <;> simp_all only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] <;> omega

/-- Every vertex of the compressed graph is the corresponding surviving old
vertex. This is an actual graph isomorphism to the induced graph. -/
def eraseIso (n : ℕ) (es : DepthOrder) (h : Fin (n+1)) :
    sourceGraph n (eraseVertex es h.val) ≃g
      (sourceGraph (n+1) es).induce {x | x≠h} where
  toEquiv := finSuccAboveEquiv h
  map_rel_iff' := by
    intro x y
    change ((h.succAbove x≠h.succAbove y) ∧
      (((h.succAbove x).val,(h.succAbove y).val)∈es ∨
       ((h.succAbove y).val,(h.succAbove x).val)∈es)) ↔
      (x≠y ∧ ((x.val,y.val)∈eraseVertex es h.val ∨
        (y.val,x.val)∈eraseVertex es h.val))
    simp only [succAbove_val,erase_pair]
    exact and_congr (not_congr h.succAbove_right_injective.eq_iff) Iff.rfl

/-- Retained vertices keep their increasing relative order. -/
theorem eraseIso_order {n : ℕ} (es : DepthOrder) (h : Fin (n+1))
    (x y : Fin n) :
    ((eraseIso n es h x).val).val < ((eraseIso n es h y).val).val ↔ x.val<y.val := by
  change h.succAbove x<h.succAbove y ↔ x<y
  exact h.succAboveOrderEmb.lt_iff_lt

/-- Exact old-rank formula for each retained vertex. -/
theorem eraseIso_rank {n : ℕ} (es : DepthOrder) (h : Fin (n+1)) (x : Fin n) :
    compress h.val ((eraseIso n es h x).val).val=x.val := by
  change compress h.val (h.succAbove x).val=x.val
  rw [succAbove_val,compress_expand]

end ExactPath.NestedDepth

namespace ExactPath.NestedDepth
open scoped Classical
open FiniteReport

theorem deletable_spec (es : DepthOrder) (h : ℕ) :
    deletable es h=true ↔
      (es.filter (fun e => e.1=h || e.2=h)).length=1 ∧
      sort (·≤·) ((eraseVertex es h).map (fun e => e.2-e.1))=List.range' 1 (es.length-1) := by
  simp [deletable]

/-- A true deletion check removes a genuine degree-one graph vertex. Ordered,
bounded endpoints are the literal input invariant, not a treehood provider. -/
theorem deletable_degree_one (n : ℕ) (es : DepthOrder) (h : Fin n)
    (hb : ∀ e∈es,e.1<e.2 ∧ e.2<n) (hd : deletable es h.val=true) :
    (sourceGraph n es).degree h=1 := by
  classical
  apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
  have hlen : (es.filter (fun e => e.1=h.val || e.2=h.val)).length=1 := by
    exact (deletable_spec _ _).mp hd |>.1
  obtain ⟨e,he⟩ := List.length_eq_one_iff.mp hlen
  have hemem : e∈es ∧ (e.1=h.val ∨ e.2=h.val) := by
    have hm : e∈es.filter (fun e => e.1=h.val || e.2=h.val) := by rw [he]; simp
    simpa only [List.mem_filter,Bool.or_eq_true,decide_eq_true_eq] using hm
  have heb := hb e hemem.1
  have onlyedge (f : ℕ × ℕ) (hf : f∈es) (hi : f.1=h.val ∨ f.2=h.val) : f=e := by
    have hm : f∈es.filter (fun e => e.1=h.val || e.2=h.val) := by
      simpa only [List.mem_filter,Bool.or_eq_true,decide_eq_true_eq] using And.intro hf hi
    simpa only [he,List.mem_singleton] using hm
  rcases hemem.2 with he1 | he2
  · let w : Fin n := ⟨e.2,heb.2⟩
    refine ⟨w,⟨?_,Or.inl ?_⟩,?_⟩
    · intro hw
      have := congrArg Fin.val hw
      dsimp [w] at this
      omega
    · simpa only [w,←he1] using hemem.1
    · intro v hv
      apply Fin.ext
      rcases hv.2 with hv | hv
      · have hh := congrArg Prod.snd (onlyedge (h.val,v.val) hv (Or.inl rfl))
        exact hh
      · have hh := onlyedge (v.val,h.val) hv (Or.inr rfl)
        have := congrArg Prod.snd hh
        omega
  · let w : Fin n := ⟨e.1,by omega⟩
    refine ⟨w,⟨?_,Or.inr ?_⟩,?_⟩
    · intro hw
      have := congrArg Fin.val hw
      dsimp [w] at this
      omega
    · simpa only [w,←he2] using hemem.1
    · intro v hv
      apply Fin.ext
      rcases hv.2 with hv | hv
      · have hh := onlyedge (h.val,v.val) hv (Or.inl rfl)
        have := congrArg Prod.fst hh
        omega
      · exact congrArg Prod.fst (onlyedge (v.val,h.val) hv (Or.inr rfl))

end ExactPath.NestedDepth

namespace ExactPath.NestedDepth
open scoped Classical
open FiniteReport IntervalExperiment
set_option maxHeartbeats 0

private theorem retained_incident_lengths (es : DepthOrder) (h : ℕ) :
    (eraseVertex es h).length +
      (es.filter (fun e => e.1=h || e.2=h)).length=es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases h1 : e.1=h <;> by_cases h2 : e.2=h <;>
      simp_all [eraseVertex,List.filter_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem deletable_length {es : DepthOrder} {h : ℕ} (hd : deletable es h=true) :
    (eraseVertex es h).length+1=es.length := by
  have hh := retained_incident_lengths es h
  have hi : (es.filter (fun e => e.1=h || e.2=h)).length=1 :=
    ((deletable_spec _ _).mp hd).1
  rwa [hi] at hh

theorem erase_bounded {n : ℕ} {es : DepthOrder} (h : Fin (n+1))
    (hb : Bounded (n+1) es) : Bounded n (eraseVertex es h.val) := by
  rintro e he
  change e∈(es.filter (fun e => e.1!=h.val && e.2!=h.val)).map _ at he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  have hh : f∈es ∧ f.1≠h.val ∧ f.2≠h.val := by simpa only [List.mem_filter,Bool.and_eq_true,bne_iff_ne] using hf
  obtain ⟨hf,hf1,hf2⟩ := hh
  have hfb := hb f hf
  constructor
  · exact (compress_lt_compress hf1 hf2).mpr hfb.1
  · change compress h.val f.2<n
    have hh := h.isLt
    unfold compress
    split_ifs <;> omega

/-- A supplied literal rank order, not a newly chosen labeling. -/
theorem literal_graceful_of_nodup {n : ℕ} (es : DepthOrder)
    (hb : Bounded (n+1) es) (hlen : es.length=n)
    (hn : (es.map (fun e => e.2-e.1)).Nodup) :
    IsGracefulOrder (sourceGraph (n+1) es) (Equiv.refl _) := by
  change IsGracefulOrder (rankGraph (n+1) es) (Equiv.refl _)
  apply (isGracefulOrder_iff_length_injective _ ((rankGraph_card_edges hb (hn.of_map _)).trans hlen)).mpr
  intro e f hef
  obtain ⟨e,rfl⟩ := (listedEdgeEquiv hb).surjective e
  obtain ⟨f,rfl⟩ := (listedEdgeEquiv hb).surjective f
  have heq : difference e.val=difference f.val := by
    change edgeLength (fun x : Fin (n+1) => x.val) (listedEdge hb e).val =
      edgeLength (fun x : Fin (n+1) => x.val) (listedEdge hb f).val at hef
    simpa only [listedEdge_length] using hef
  have heq' : e=f := Subtype.ext (List.inj_on_of_nodup_map hn e.property f.property heq)
  rw [heq']

theorem deletable_palette_nodup {es : DepthOrder} {h : ℕ} (hd : deletable es h=true) :
    ((eraseVertex es h).map (fun e => e.2-e.1)).Nodup := by
  have he : sort (·≤·) ((eraseVertex es h).map (fun e => e.2-e.1))=
      List.range' 1 (es.length-1) := ((deletable_spec _ _).mp hd).2
  have hp := sort_perm (·≤·) ((eraseVertex es h).map (fun e => e.2-e.1))
  rw [he] at hp
  exact hp.nodup_iff.mp (List.nodup_range')

/-- A successful checker step gives an actual induced tree, with exactly the
inherited compressed labeling graceful. There is no relabeling choice. -/
theorem deletable_actual_step {n : ℕ} (es : DepthOrder) (h : Fin (n+2))
    (hb : Bounded (n+2) es) (hlen : es.length=n+1)
    (ht : (sourceGraph (n+2) es).IsTree) (hd : deletable es h.val=true) :
    (sourceGraph (n+1) (eraseVertex es h.val)).IsTree ∧
    IsGracefulOrder (sourceGraph (n+1) (eraseVertex es h.val)) (Equiv.refl _) := by
  classical
  constructor
  · apply (eraseIso (n+1) es h).isTree_iff.mpr
    exact tree_delete_leaf _ ht (deletable_degree_one _ es h hb hd)
  · apply literal_graceful_of_nodup _ (erase_bounded h hb) ?_ (deletable_palette_nodup hd)
    have hh := deletable_length hd
    omega

end ExactPath.NestedDepth

namespace ExactPath.NestedDepth
open scoped Classical
open FiniteReport IntervalExperiment
open scoped Classical
set_option maxHeartbeats 0

/-- Conversely, an actual leaf has exactly one incident listed edge when the
literal edge inventory is duplicate-free. -/
theorem degree_one_incident_length {n : ℕ} (es : DepthOrder) (h : Fin n)
    (hb : Bounded n es) (hn : es.Nodup) (hd : (sourceGraph n es).degree h=1) :
    (es.filter (fun e => e.1=h.val || e.2=h.val)).length=1 := by
  classical
  obtain ⟨w,hw,hu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hd
  let p := (min h.val w.val,max h.val w.val)
  have hp : p∈es := by
    rcases hw.2 with he | he
    · have heh := hb _ he
      simpa only [p,min_eq_left heh.1.le,max_eq_right heh.1.le] using he
    · have heh := hb _ he
      simpa only [p,min_eq_right heh.1.le,max_eq_left heh.1.le] using he
  have hpi : p.1=h.val ∨ p.2=h.val := by dsimp [p]; omega
  have only (e : ℕ × ℕ) (he : e∈es) (hi : e.1=h.val ∨ e.2=h.val) : e=p := by
    have hh := hb e he
    rcases hi with h1 | h2
    · let v : Fin n := ⟨e.2,hh.2⟩
      have hadj : (sourceGraph n es).Adj h v := by
        refine ⟨?_,Or.inl ?_⟩
        · intro hv; have := congrArg Fin.val hv; dsimp [v] at this; omega
        · simpa only [v,←h1] using he
      have hv := congrArg Fin.val (hu v hadj)
      apply Prod.ext <;> dsimp [p,v] at * <;> omega
    · let v : Fin n := ⟨e.1,hh.1.trans hh.2⟩
      have hadj : (sourceGraph n es).Adj h v := by
        refine ⟨?_,Or.inr ?_⟩
        · intro hv; have := congrArg Fin.val hv; dsimp [v] at this; omega
        · simpa only [v,←h2] using he
      have hv := congrArg Fin.val (hu v hadj)
      apply Prod.ext <;> dsimp [p,v] at * <;> omega
  have hpperm : (es.filter (fun e => e.1=h.val || e.2=h.val)).Perm [p] := by
    apply (List.perm_ext_iff_of_nodup (hn.filter _) (by simp)).mpr
    intro e
    simp only [List.mem_filter,Bool.or_eq_true,decide_eq_true_eq,List.mem_singleton]
    constructor
    · exact fun he => only e he.1 he.2
    · intro he; subst e; exact ⟨hp,hpi⟩
  simpa using hpperm.length_eq

/-- Sorting changes edge-list order only, never the named graph. -/
theorem sourceGraph_sort (n : ℕ) (es : DepthOrder) (le : (ℕ × ℕ) → (ℕ × ℕ) → Bool) :
    sourceGraph n (sort le es)=sourceGraph n es := by
  ext x y
  change (x≠y ∧ ((x.val,y.val)∈sort le es ∨ (y.val,x.val)∈sort le es)) ↔ _
  simp only [mem_sort]
  rfl

end ExactPath.NestedDepth

namespace ExactPath.NestedDepth
open scoped Classical
open FiniteReport IntervalExperiment
open scoped Classical
set_option maxHeartbeats 0

theorem literal_palette_of_graceful {n : ℕ} (es : DepthOrder)
    (hb : Bounded (n+1) es) (hn : es.Nodup)
    (hg : IsGracefulOrder (sourceGraph (n+1) es) (Equiv.refl _)) :
    (es.map (fun e => e.2-e.1)).Perm (List.range' 1 n) := by
  change IsGracefulOrder (rankGraph (n+1) es) (Equiv.refl _) at hg
  obtain ⟨f,hf⟩ := hg
  have color (e : {e // e∈es}) :
      difference e.val=(f.colors (listedEdge hb e)).val+1 := by
    have hh := f.edge_length (listedEdge hb e)
    rw [hf] at hh
    simpa only [Equiv.refl_apply,listedEdge_length] using hh
  have hnodup : (es.map (fun e => e.2-e.1)).Nodup := by
    apply hn.map_on
    intro e he g hg heq
    have hc : f.colors (listedEdge hb ⟨e,he⟩)=f.colors (listedEdge hb ⟨g,hg⟩) := by
      apply Fin.ext
      have h1 := color ⟨e,he⟩
      have h2 := color ⟨g,hg⟩
      change e.2-e.1 = _ at h1
      change g.2-g.1 = _ at h2
      change e.2-e.1=g.2-g.1 at heq
      exact Nat.add_right_cancel (h1.symm.trans (heq.trans h2))
    exact congrArg Subtype.val ((listedEdgeEquiv hb).injective (f.colors.injective hc))
  apply (List.perm_ext_iff_of_nodup hnodup (List.nodup_range')).mpr
  intro d
  constructor
  · rintro hd
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    have hh := color ⟨e,he⟩
    have hv := (f.colors (listedEdge hb ⟨e,he⟩)).isLt
    simp only [List.mem_range'_1]
    change e.2-e.1 = _ at hh
    omega
  · intro hd
    have hd' : 1≤d ∧ d<1+n := by simpa only [List.mem_range'_1] using hd
    let q : Fin n := ⟨d-1,by omega⟩
    obtain ⟨e,he⟩ := (listedEdgeEquiv hb).surjective (f.colors.symm q)
    have hc := color e
    change listedEdge hb e=f.colors.symm q at he
    rw [he,Equiv.apply_symm_apply] at hc
    apply List.mem_map.mpr
    refine ⟨e.val,e.property,?_⟩
    dsimp [q,difference] at hc
    omega

theorem erase_nodup {es : DepthOrder} {h : ℕ} (hn : es.Nodup) :
    (eraseVertex es h).Nodup := by
  unfold eraseVertex
  apply (hn.filter _).map_on
  intro e he f hf heq
  have he' : e.1≠h ∧ e.2≠h := by
    simp only [List.mem_filter,Bool.and_eq_true,bne_iff_ne] at he
    exact he.2
  have hf' : f.1≠h ∧ f.2≠h := by
    simp only [List.mem_filter,Bool.and_eq_true,bne_iff_ne] at hf
    exact hf.2
  have h1 : compress h e.1=compress h f.1 := congrArg Prod.fst heq
  have h2 : compress h e.2=compress h f.2 := congrArg Prod.snd heq
  apply Prod.ext
  · simpa only [expand_compress h _ he'.1,expand_compress h _ hf'.1] using congrArg (expand h) h1
  · simpa only [expand_compress h _ he'.2,expand_compress h _ hf'.2] using congrArg (expand h) h2

/-- Exact equivalence with all literal inherited-order leaf deletions in the
experiment's range. The upper-bound argument cannot omit any legal deletion. -/
theorem deletable_iff_actual {n : ℕ} (es : DepthOrder) (h : Fin (n+2))
    (hb : Bounded (n+2) es) (hn : es.Nodup) (hlen : es.length=n+1) (hsmall : n≤33) :
    deletable es h.val=true ↔
      (sourceGraph (n+2) es).degree h=1 ∧
      IsGracefulOrder (sourceGraph (n+1) (eraseVertex es h.val)) (Equiv.refl _) := by
  constructor
  · intro hd
    refine ⟨deletable_degree_one _ es h hb hd,?_⟩
    apply literal_graceful_of_nodup _ (erase_bounded h hb) ?_ (deletable_palette_nodup hd)
    have hh := deletable_length hd
    omega
  · rintro ⟨hdegree,hg⟩
    have hinc := degree_one_incident_length es h hb hn hdegree
    have hpal := literal_palette_of_graceful _ (erase_bounded h hb) (erase_nodup hn) hg
    have hsort := sort_eq_range_of_perm hpal hsmall
    apply (deletable_spec _ _).mpr
    refine ⟨hinc,?_⟩
    simpa only [hlen,Nat.add_sub_cancel] using hsort

end ExactPath.NestedDepth
