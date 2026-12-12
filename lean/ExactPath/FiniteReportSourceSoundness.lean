import ExactPath.FiniteReportSourceData
import ExactPath.FiniteReportGraphCertificates
import ExactPath.TipGapFiniteGraph

/-! Literal source constructions and independent earlier-parent certificates.
The checked maps connect the original input's vertex identities to the reported
rank graph. No source graph is defined from the output graph. -/
namespace ExactPath.FiniteReport
set_option maxHeartbeats 0

/-- Literal adjacency on the declared source vertex set. -/
def sourceGraph (order : ℕ) (es : List SourceEdge) : SimpleGraph (Fin order) where
  Adj x y := x≠y ∧ ((x.val,y.val)∈es ∨ (y.val,x.val)∈es)
  symm := by intro x y h; exact ⟨Ne.symm h.1,h.2.symm⟩
  loopless := ⟨by intro x h; exact h.1 rfl⟩

def SourceInput.graph (I : SourceInput) : SimpleGraph (Fin I.order) :=
  sourceGraph I.order I.edges

private theorem oriented_pair (a b x y : ℕ) :
    (sourceOrient (a,b)=(x,y) ∨ sourceOrient (a,b)=(y,x)) ↔
      ((a=x ∧ b=y) ∨ (a=y ∧ b=x)) := by
  have hh (x y : ℕ) : sourceOrient (a,b)=(x,y) ↔ min a b=x ∧ max a b=y := by
    constructor
    · intro h; exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
    · rintro ⟨h1,h2⟩; exact Prod.ext h1 h2
  exact (or_congr (hh x y) (hh y x)).trans (by omega)

/-- Sorting by length and orienting edges preserves literal undirected edges. -/
theorem sourceNormalize_pair (es : List SourceEdge) (x y : ℕ) :
    ((x,y)∈sourceNormalize es ∨ (y,x)∈sourceNormalize es) ↔
      ((x,y)∈es ∨ (y,x)∈es) := by
  unfold sourceNormalize
  simp only [mem_sort,List.mem_map]
  rw [← exists_or]
  constructor
  · rintro ⟨e,he⟩
    have hmem : e∈es := he.elim And.left And.left
    have hp : sourceOrient e=(x,y) ∨ sourceOrient e=(y,x) :=
      he.elim (fun h=>Or.inl h.2) (fun h=>Or.inr h.2)
    rcases (oriented_pair e.1 e.2 x y).mp hp with h | h
    · left; simpa only [←h.1,←h.2] using hmem
    · right; simpa only [←h.1,←h.2] using hmem
  · intro h
    rcases h with h | h
    · refine ⟨(x,y),?_⟩
      rcases (oriented_pair x y x y).mpr (Or.inl ⟨rfl,rfl⟩) with hh | hh
      · exact Or.inl ⟨h,hh⟩
      · exact Or.inr ⟨h,hh⟩
    · refine ⟨(y,x),?_⟩
      rcases (oriented_pair y x x y).mpr (Or.inr ⟨rfl,rfl⟩) with hh | hh
      · exact Or.inl ⟨h,hh⟩
      · exact Or.inr ⟨h,hh⟩

private def sourceFinMap (n : ℕ) (ranks : List ℕ) (v : Fin (n+1)) : Fin (n+1) :=
  ⟨sourceMapVal n ranks v.val, Nat.mod_lt _ (by omega)⟩

private theorem sourceFinMap_injective {n : ℕ} {ranks inverse : List ℕ}
    (h : SourceInverse n ranks inverse) : Function.Injective (sourceFinMap n ranks) := by
  intro x y he
  apply Fin.ext
  have hh := congrArg (fun v : Fin (n+1) => sourceMapVal n inverse v.val) he
  simpa only [sourceFinMap,h x,h y] using hh

private noncomputable def sourceEquiv {n : ℕ} {ranks inverse : List ℕ}
    (h : SourceInverse n ranks inverse) : Fin (n+1) ≃ Fin (n+1) :=
  Equiv.ofBijective (sourceFinMap n ranks)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨sourceFinMap_injective h,rfl⟩)

/-- The fixture graph is the literal edge list whenever its bound check passes. -/
theorem GraphFixture.adj_iff_pair (F : GraphFixture) (h : F.valid=true)
    (x y : Fin (F.edges.length+1)) :
    F.graph.Adj x y ↔ x≠y ∧ ((x.val,y.val)∈F.edges ∨ (y.val,x.val)∈F.edges) := by
  change ((∃ i,F.edge i=s(x,y)) ∧ x≠y) ↔ _
  constructor
  · rintro ⟨⟨i,hi⟩,hne⟩
    refine ⟨hne,?_⟩
    have hb := GraphFixture.validRows_get h i
    have h1 := Nat.mod_eq_of_lt (show (F.edges.get i).1<F.edges.length+1 by omega)
    have h2 := Nat.mod_eq_of_lt (show (F.edges.get i).2<F.edges.length+1 by omega)
    rcases Sym2.eq_iff.mp hi with he | he
    · left
      have hx := congrArg Fin.val he.1
      have hy := congrArg Fin.val he.2
      simp only [h1,h2] at hx hy
      simpa only [←hx,←hy] using List.get_mem F.edges i
    · right
      have hx := congrArg Fin.val he.1
      have hy := congrArg Fin.val he.2
      simp only [h1,h2] at hx hy
      simpa only [←hx,←hy] using List.get_mem F.edges i
  · rintro ⟨hne,he | he⟩
    · obtain ⟨i,hi⟩ := List.get_of_mem he
      refine ⟨⟨i,?_⟩,hne⟩
      simp only [GraphFixture.edge,hi,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt]
    · obtain ⟨i,hi⟩ := List.get_of_mem he
      refine ⟨⟨i,?_⟩,hne⟩
      simp only [GraphFixture.edge,hi,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt]
      exact Sym2.eq_swap

private theorem mapped_pair_iff {n : ℕ} {es : List SourceEdge} {ranks inverse : List ℕ}
    (hb : ∀ e∈es,e.1<n+1 ∧ e.2<n+1) (hi : SourceInverse n ranks inverse)
    (x y : Fin (n+1)) :
    (((sourceFinMap n ranks x).val,(sourceFinMap n ranks y).val)∈sourceMapEdges n ranks es ∨
      ((sourceFinMap n ranks y).val,(sourceFinMap n ranks x).val)∈sourceMapEdges n ranks es) ↔
      ((x.val,y.val)∈es ∨ (y.val,x.val)∈es) := by
  simp only [sourceMapEdges,List.mem_map]
  constructor
  · intro hh
    rcases hh with ⟨e,he,hh⟩ | ⟨e,he,hh⟩
    · have h1 : (⟨e.1,(hb e he).1⟩ : Fin (n+1))=x := sourceFinMap_injective hi
        (Fin.ext (congrArg Prod.fst hh))
      have h2 : (⟨e.2,(hb e he).2⟩ : Fin (n+1))=y := sourceFinMap_injective hi
        (Fin.ext (congrArg Prod.snd hh))
      left
      simpa only [←congrArg Fin.val h1,←congrArg Fin.val h2] using he
    · have h1 : (⟨e.1,(hb e he).1⟩ : Fin (n+1))=y := sourceFinMap_injective hi
        (Fin.ext (congrArg Prod.fst hh))
      have h2 : (⟨e.2,(hb e he).2⟩ : Fin (n+1))=x := sourceFinMap_injective hi
        (Fin.ext (congrArg Prod.snd hh))
      right
      simpa only [←congrArg Fin.val h1,←congrArg Fin.val h2] using he
  · intro hh
    rcases hh with hh | hh
    · exact Or.inl ⟨(x.val,y.val),hh,rfl⟩
    · exact Or.inr ⟨(y.val,x.val),hh,rfl⟩

/-- A checked rank permutation gives an actual source-to-output isomorphism. -/
noncomputable def sourceIsoOfCheck (F : GraphFixture) (hf : F.valid=true)
    (es : List SourceEdge) (ranks inverse : List ℕ)
    (hb : ∀ e∈es,e.1<F.edges.length+1 ∧ e.2<F.edges.length+1)
    (hi : SourceInverse F.edges.length ranks inverse)
    (he : sourceNormalize (sourceMapEdges F.edges.length ranks es)=F.edges) :
    sourceGraph (F.edges.length+1) es ≃g F.graph where
  toEquiv := sourceEquiv hi
  map_rel_iff' := by
    intro x y
    rw [F.adj_iff_pair hf]
    change (sourceFinMap _ ranks x≠sourceFinMap _ ranks y ∧ _) ↔ (x≠y ∧ _)
    have hp := (sourceNormalize_pair (sourceMapEdges F.edges.length ranks es)
      (sourceFinMap _ ranks x).val (sourceFinMap _ ranks y).val).trans
        (mapped_pair_iff hb hi x y)
    rw [he] at hp
    exact and_congr (not_congr (sourceFinMap_injective hi).eq_iff) hp

@[simp] theorem sourceIsoOfCheck_rank (F : GraphFixture) (hf : F.valid=true)
    (es : List SourceEdge) (ranks inverse : List ℕ)
    (hb : ∀ e∈es,e.1<F.edges.length+1 ∧ e.2<F.edges.length+1)
    (hi : SourceInverse F.edges.length ranks inverse)
    (he : sourceNormalize (sourceMapEdges F.edges.length ranks es)=F.edges)
    (v : Fin (F.edges.length+1)) :
    (sourceIsoOfCheck F hf es ranks inverse hb hi he v).val=
      sourceMapVal F.edges.length ranks v.val := rfl

noncomputable def SourceCertificate.inputIso (C : SourceCertificate) (F : GraphFixture)
    (hc : C.Valid F) (hf : F.valid=true) : C.input.graph ≃g F.graph := by
  have hb : ∀ e∈C.input.edges,e.1<F.edges.length+1 ∧ e.2<F.edges.length+1 := by
    simpa only [hc.1] using hc.2.1
  change sourceGraph C.input.order C.input.edges ≃g F.graph
  rw [hc.1]
  exact sourceIsoOfCheck F hf C.input.edges C.ranks C.inverse hb hc.2.2.1 hc.2.2.2.1

private def sourceParentCode (n : ℕ) (parents : List ℕ)
    (hp : ∀ i : Fin n,parents.getD i.val 0 < i.val+1) : TipGap.Finite.ParentCode n :=
  fun i => ⟨parents.getD i.val 0,lt_of_lt_of_le (hp i) (by have := i.isLt; omega)⟩

private noncomputable def sourceParentIso (n : ℕ) (parents : List ℕ)
    (hp : ∀ i : Fin n,parents.getD i.val 0 < i.val+1) :
    TipGap.Finite.codeGraph (sourceParentCode n parents hp) ≃g
      sourceGraph (n+1) (sourceParentEdges n parents) where
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    intro x y
    change (x≠y ∧ _) ↔ ((∃ i,TipGap.Finite.codeEdge _ i=s(x,y)) ∧ x≠y)
    simp only [sourceParentEdges,List.mem_map,List.mem_range]
    constructor
    · rintro ⟨hne,⟨i,hi,hh⟩ | ⟨i,hi,hh⟩⟩
      · refine ⟨⟨⟨i,hi⟩,?_⟩,hne⟩
        apply Sym2.eq_iff.mpr; left
        exact ⟨Fin.ext (congrArg Prod.fst hh),Fin.ext (congrArg Prod.snd hh)⟩
      · refine ⟨⟨⟨i,hi⟩,?_⟩,hne⟩
        apply Sym2.eq_iff.mpr; right
        exact ⟨Fin.ext (congrArg Prod.fst hh),Fin.ext (congrArg Prod.snd hh)⟩
    · rintro ⟨⟨i,hi⟩,hne⟩
      refine ⟨hne,?_⟩
      rcases Sym2.eq_iff.mp hi with hi | hi
      · exact Or.inl ⟨i.val,i.isLt,Prod.ext (congrArg Fin.val hi.1) (congrArg Fin.val hi.2)⟩
      · exact Or.inr ⟨i.val,i.isLt,Prod.ext (congrArg Fin.val hi.1) (congrArg Fin.val hi.2)⟩

/-- Independent earlier-parent reconstruction proves genuine treehood. -/
theorem SourceCertificate.isTree (C : SourceCertificate) (F : GraphFixture)
    (hc : C.Valid F) (hf : F.valid=true) : F.graph.IsTree := by
  obtain ⟨_,_,_,_,_,hp,hi,he⟩ := hc
  have hb : ∀ e∈sourceParentEdges F.edges.length C.treeParents,
      e.1<F.edges.length+1 ∧ e.2<F.edges.length+1 := by
    intro e hem
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hem
    have hh : i<F.edges.length := List.mem_range.mp hi
    have hh' := hp ⟨i,hh⟩
    change C.treeParents.getD i 0 < i+1 at hh'
    exact ⟨by omega,by omega⟩
  let e : TipGap.Finite.codeGraph (sourceParentCode F.edges.length C.treeParents hp) ≃g F.graph :=
    (sourceParentIso F.edges.length C.treeParents hp).trans
    (sourceIsoOfCheck F hf _ C.treeRanks C.treeInverse hb hi he)
  apply (SimpleGraph.Iso.isTree_iff e).mp
  exact TipGap.Finite.codeGraph_isTree (fun i => hp i)

theorem SourceCertificate.input_isTree (C : SourceCertificate) (F : GraphFixture)
    (hc : C.Valid F) (hf : F.valid=true) : C.input.graph.IsTree :=
  (C.inputIso F hc hf).isTree_iff.mpr (C.isTree F hc hf)

/-- The reported ranks label the independent original source graph. -/
noncomputable def SourceCertificate.inputLabeling (C : SourceCertificate) (F : GraphFixture)
    (hc : C.Valid F) (hf : F.valid=true) : GracefulLabeling C.input.graph F.edges.length :=
  (F.labeling hf).pullback (C.inputIso F hc hf)

noncomputable def SourceCertificate.inputAlphaLabeling (C : SourceCertificate) (F : GraphFixture)
    (hc : C.Valid F) (hf : F.valid=true) (cut : ℕ) (ha : F.crossed cut=true) :
    AlphaLabeling C.input.graph F.edges.length :=
  (F.alphaLabeling hf cut ha).pullback (C.inputIso F hc hf)

end ExactPath.FiniteReport
