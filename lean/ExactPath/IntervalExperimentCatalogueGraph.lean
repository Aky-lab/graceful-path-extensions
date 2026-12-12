import ExactPath.IntervalExperimentCatalogueBounds
import ExactPath.BlockJoinGraph
import Mathlib.Data.List.NodupEquivFin

namespace ExactPath.IntervalExperiment
set_option maxHeartbeats 0

/-- The actual simple graph on ranks, retaining exactly the listed undirected edges. -/
def rankGraph (n : ℕ) (es : Order) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ((x.val,y.val) ∈ es ∨ (y.val,x.val) ∈ es)
  symm := by intro x y h; exact ⟨h.1.symm,h.2.symm⟩
  loopless := ⟨by intro x h; exact h.1 rfl⟩

instance (n : ℕ) (es : Order) : DecidableRel (rankGraph n es).Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

@[simp] theorem rankGraph_adj (n : ℕ) (es : Order) (x y : Fin n) :
    (rankGraph n es).Adj x y ↔ x ≠ y ∧ ((x.val,y.val) ∈ es ∨ (y.val,x.val) ∈ es) := Iff.rfl

theorem rankGraph_adj_of_mem {n : ℕ} {es : Order} (hb : Bounded n es)
    {x y : Fin n} (h : (x.val,y.val) ∈ es) : (rankGraph n es).Adj x y := by
  refine ⟨?_,Or.inl h⟩
  intro heq
  have := (hb _ h).1
  rw [heq] at this
  omega

def listedEdge {n : ℕ} {es : Order} (hb : Bounded n es) (e : {e // e ∈ es}) :
    (rankGraph n es).edgeSet :=
  ⟨s((⟨e.val.1,(hb e.val e.property).1.trans (hb e.val e.property).2⟩ : Fin n),
      (⟨e.val.2,(hb e.val e.property).2⟩ : Fin n)),rankGraph_adj_of_mem hb e.property⟩

theorem listedEdge_bijective {n : ℕ} {es : Order} (hb : Bounded n es) :
    Function.Bijective (listedEdge hb) := by
  constructor
  · intro a b hab
    have he := congrArg Subtype.val hab
    rcases Sym2.eq_iff.mp he with he | he
    · apply Subtype.ext
      exact Prod.ext (congrArg Fin.val he.1) (congrArg Fin.val he.2)
    · have ha := (hb a.val a.property).1
      have hb := (hb b.val b.property).1
      have h1 := congrArg Fin.val he.1
      have h2 := congrArg Fin.val he.2
      dsimp only at h1 h2
      omega
  · rintro ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      change x≠y ∧ ((x.val,y.val) ∈ es ∨ (y.val,x.val) ∈ es) at he
      rcases he.2 with h | h
      · refine ⟨⟨(x.val,y.val),h⟩,?_⟩
        apply Subtype.ext
        rfl
      · refine ⟨⟨(y.val,x.val),h⟩,?_⟩
        apply Subtype.ext
        exact Sym2.eq_swap

noncomputable def listedEdgeEquiv {n : ℕ} {es : Order} (hb : Bounded n es) :
    {e // e ∈ es} ≃ (rankGraph n es).edgeSet :=
  Equiv.ofBijective _ (listedEdge_bijective hb)

theorem rankGraph_card_edges {n : ℕ} {es : Order} (hb : Bounded n es) (hn : es.Nodup) :
    Nat.card (rankGraph n es).edgeSet = es.length := by
  rw [← Nat.card_congr (listedEdgeEquiv hb)]
  rw [← Nat.card_congr (hn.getEquiv es)]
  simp

@[simp] theorem rankGraph_sortEdges (n : ℕ) (es : Order) :
    rankGraph n (sortEdges es) = rankGraph n es := by
  ext x y
  simp only [rankGraph_adj]
  exact and_congr_right (fun _ => or_congr (sortEdges_mem _ _) (sortEdges_mem _ _))

theorem rankGraph_orientEdges {n : ℕ} {es : Order} (hb : Bounded n es) :
    rankGraph n (es.map orientEdge) = rankGraph n es := by
  have hh : es.map orientEdge = es := by
    conv_rhs => rw [← List.map_id es]
    apply List.map_congr_left
    intro e he
    have := (hb e he).1.le
    simp [orientEdge,min_eq_left this,max_eq_right this]
  rw [hh]

/-- Reflection preserves the actual graph, not merely its length multiset. -/
def reflectionHom {n : ℕ} {es : Order} (hlen : es.length+1=n) :
    rankGraph n es →g rankGraph n (reflectEdges es.length es) where
  toFun := Fin.rev
  map_rel' := by
    intro x y h
    refine ⟨fun he => h.1 (Fin.rev_injective he),?_⟩
    rcases h.2 with h | h
    · right
      apply List.mem_map.mpr
      refine ⟨(x.val,y.val),h,?_⟩
      apply Prod.ext <;> simp only [Fin.val_rev] <;> omega
    · left
      apply List.mem_map.mpr
      refine ⟨(y.val,x.val),h,?_⟩
      apply Prod.ext <;> simp only [Fin.val_rev] <;> omega

theorem normalize_connected {n : ℕ} {es : Order} (hb : Bounded n es)
    (hlen : es.length+1=n) (hc : (rankGraph n es).Connected) :
    (rankGraph n (normalize es)).Connected := by
  have hg : rankGraph n (sortEdges (es.map orientEdge)) = rankGraph n es := by
    rw [rankGraph_sortEdges,rankGraph_orientEdges hb]
  unfold normalize
  dsimp only
  split
  · rwa [hg]
  · rw [rankGraph_sortEdges]
    have hl : (sortEdges (es.map orientEdge)).length+1=n := by simpa using hlen
    have hc' : (rankGraph n (sortEdges (es.map orientEdge))).Connected := hg ▸ hc
    have hconn := SimpleGraph.Connected.map (reflectionHom hl)
      (show Function.Surjective (reflectionHom hl) from Fin.rev_bijective.2) hc'
    simpa only [sortEdges_length,List.length_map] using hconn

/-- Every raw join retains each input edge and one actual bridge. -/
def rawJoin (outer inside : Order) (size : ℕ) (cut : Cut) (flip : Bool) : Order :=
  raised outer size cut.gap ++ [cut.bridge] ++ placeInner inside size cut.gap flip

def outerVertex {n size : ℕ} (hsize : size≤n) (gap : ℕ) (v : Fin (n-size)) : Fin n :=
  ⟨raiseRank size gap v.val,by have := raiseRank_bounds (size:=size) (gap:=gap) v.isLt; omega⟩

def innerVertex {n size : ℕ} (gap : ℕ) (hgap : gap+size≤n) (flip : Bool)
    (v : Fin size) : Fin n :=
  ⟨gap+(if flip then v.rev else v).val,by
    have := (if flip then v.rev else v).isLt
    omega⟩

theorem outerVertex_injective {n size : ℕ} (hs : size≤n) (gap : ℕ) :
    Function.Injective (outerVertex hs gap) := by
  intro x y h
  apply Fin.ext
  exact raiseRank_injective size gap (congrArg Fin.val h)

theorem innerVertex_injective {n size : ℕ} (gap : ℕ) (hg : gap+size≤n) (flip : Bool) :
    Function.Injective (innerVertex gap hg flip) := by
  intro x y h
  have h' := congrArg Fin.val h
  cases flip <;> simp only [innerVertex, Bool.false_eq_true, ↓reduceIte, Fin.val_rev] at h'
  · exact Fin.ext (by omega)
  · have := x.isLt
    have := y.isLt
    exact Fin.ext (by omega)

def outerJoinHom {n size : ℕ} (hs : size≤n) (outer inside : Order) (cut : Cut) (flip : Bool) :
    rankGraph (n-size) outer →g rankGraph n (rawJoin outer inside size cut flip) where
  toFun := outerVertex hs cut.gap
  map_rel' := by
    intro x y h
    refine ⟨fun he => h.1 (outerVertex_injective hs cut.gap he),?_⟩
    rcases h.2 with h | h
    · left
      apply List.mem_append_left
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨(x.val,y.val),h,rfl⟩
    · right
      apply List.mem_append_left
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨(y.val,x.val),h,rfl⟩

def innerJoinHom {n size : ℕ} (outer inside : Order) (cut : Cut)
    (hg : cut.gap+size≤n) (flip : Bool) :
    rankGraph size inside →g rankGraph n (rawJoin outer inside size cut flip) where
  toFun := innerVertex cut.gap hg flip
  map_rel' := by
    intro x y h
    refine ⟨fun he => h.1 (innerVertex_injective cut.gap hg flip he),?_⟩
    cases flip
    · rcases h.2 with h | h
      · left
        apply List.mem_append_right
        exact List.mem_map.mpr ⟨(x.val,y.val),h,rfl⟩
      · right
        apply List.mem_append_right
        exact List.mem_map.mpr ⟨(y.val,x.val),h,rfl⟩
    · rcases h.2 with h | h
      · right
        apply List.mem_append_right
        apply List.mem_map.mpr
        refine ⟨(x.val,y.val),h,?_⟩
        apply Prod.ext <;> simp only [innerVertex, ↓reduceIte, Fin.val_rev] <;>
          have := x.isLt <;> have := y.isLt <;> omega
      · left
        apply List.mem_append_right
        apply List.mem_map.mpr
        refine ⟨(y.val,x.val),h,?_⟩
        apply Prod.ext <;> simp only [innerVertex, ↓reduceIte, Fin.val_rev] <;>
          have := x.isLt <;> have := y.isLt <;> omega

theorem outerVertex_image {n size gap q : ℕ} (hs : size≤n) (hg : gap+size≤n)
    (hq : q<n) (hout : ¬(gap≤q ∧ q<gap+size)) :
    ∃ v : Fin (n-size), (outerVertex hs gap v).val=q := by
  by_cases h : q<gap
  · refine ⟨⟨q,by omega⟩,?_⟩
    simp [outerVertex,raiseRank,show ¬gap≤q by omega]
  · refine ⟨⟨q-size,by omega⟩,?_⟩
    simp only [outerVertex,raiseRank]
    split <;> omega

theorem innerVertex_image {n size gap q : ℕ} (hg : gap+size≤n) (flip : Bool)
    (hq : gap≤q ∧ q<gap+size) :
    ∃ v : Fin size, (innerVertex gap hg flip v).val=q := by
  let v : Fin size := ⟨q-gap,by omega⟩
  cases flip
  · exact ⟨v,by dsimp [innerVertex,v]; omega⟩
  · exact ⟨v.rev,by simp [innerVertex,v]; omega⟩

theorem rawJoin_connected {n size : ℕ} {outer inside : Order} {cut : Cut}
    (hs : 0<size) (hn : size<n) (hl : outer.length+1=n-size)
    (hc : cut ∈ cuts outer size) (ho : (rankGraph (n-size) outer).Connected)
    (hi : (rankGraph size inside).Connected) (flip : Bool) :
    (rankGraph n (rawJoin outer inside size cut flip)).Connected := by
  obtain ⟨hgap,j,q,hj,hq,hqout,hbridge⟩ := cuts_bounds hc
  have hg : cut.gap+size≤n := by omega
  let f := outerJoinHom hn.le outer inside cut flip
  let g := innerJoinHom outer inside cut hg flip
  obtain ⟨a,ha⟩ := outerVertex_image hn.le hg (by omega : q<n) hqout
  obtain ⟨b,hb⟩ := innerVertex_image hg flip
    (show cut.gap≤cut.gap+j ∧ cut.gap+j<cut.gap+size by omega)
  have hab : (rankGraph n (rawJoin outer inside size cut flip)).Adj (f a) (g b) := by
    have hf : (f a).val=q := ha
    have hg' : (g b).val=cut.gap+j := hb
    refine ⟨?_,?_⟩
    · intro he
      have := congrArg Fin.val he
      omega
    · have hm : cut.bridge ∈ rawJoin outer inside size cut flip := by
        simp [rawJoin]
      rw [hbridge] at hm
      by_cases h : q≤cut.gap+j
      · left
        simpa [hf,hg',orientEdge,min_eq_right h,max_eq_left h] using hm
      · right
        simpa [hf,hg',orientEdge,min_eq_left (by omega : cut.gap+j≤q),
          max_eq_right (by omega : cut.gap+j≤q)] using hm
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨f a,?_⟩
  intro v
  by_cases hv : cut.gap≤v.val ∧ v.val<cut.gap+size
  · obtain ⟨w,hw⟩ := innerVertex_image hg flip hv
    have hw' : g w=v := Fin.ext hw
    rw [← hw']
    exact hab.reachable.trans ((hi b w).map g)
  · obtain ⟨w,hw⟩ := outerVertex_image hn.le hg v.isLt hv
    have hw' : f w=v := Fin.ext hw
    rw [← hw']
    exact (ho a w).map f

/-- Every recursive state describes an actual connected graph on all its ranks. -/
theorem Reachable.connected {n : ℕ} {es : Order} (h : Reachable n es) :
    (rankGraph n es).Connected := by
  induction h with
  | singleton =>
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0,?_⟩
    intro v
    have : v=0 := Fin.ext (by have := v.isLt; omega)
    subst v
    exact SimpleGraph.Reachable.refl 0
  | @join n size outer inside cut hs hn hout hin hc flip iho ihi =>
    apply normalize_connected
    · exact (join_raw_invariants hs hn hout.length.2 hin.length.2
        hout.bounded hin.bounded hout.nodup hin.nodup hc flip).1
    · have hol := hout.length.2
      have hil := hin.length.2
      cases flip <;> simp [raised,placeInner] <;> omega
    · exact rawJoin_connected hs hn hout.length.2 hc iho ihi flip

/-- Tree soundness is about the literal graph, with exact edge multiplicity. -/
theorem Reachable.isTree {n : ℕ} {es : Order} (h : Reachable n es) :
    (rankGraph n es).IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨h.connected,?_⟩
  rw [rankGraph_card_edges h.bounded h.nodup]
  simpa using h.length.2

end ExactPath.IntervalExperiment
