import ExactPath.OrderedBranchSourceJoin

namespace ExactPath
namespace OrderedBranchPacketData

namespace SourceEmbedding
variable {D F : OrderedBranchPacketData}

/-- Length-explicit version needed for balanced even packets. -/
def attachWidth (A : SourceEmbedding D F) (p : Option D.E) (e : F.E)
    (b : ℕ) (hb : 0<b) (hlen : F.length e=2*b)
    (fresh : e ∉ Set.range A.edge) (parent : F.parent e=p.map A.edge) :
    SourceEmbedding (D.attach p (2*b) (by omega)) F where
  edge :=
    { toFun := Sum.elim A.edge (fun _ => e)
      inj' := by
        intro x y h
        cases x with
        | inl x => cases y with
          | inl y => exact congrArg Sum.inl (A.edge.injective h)
          | inr y => exact False.elim (fresh ⟨x,h⟩)
        | inr x => cases y with
          | inl y => exact False.elim (fresh ⟨y,h.symm⟩)
          | inr y => exact congrArg Sum.inr (@Subsingleton.elim (Fin 1) inferInstance x y) }
  length_eq x := by cases x with
    | inl x => exact A.length_eq x
    | inr x => exact hlen.symm
  parent_eq x := by
    cases x with
    | inl x =>
      change ((D.parent x).map Sum.inl).map (Sum.elim A.edge (fun _ => e)) = _
      simpa [Option.map_map] using A.parent_eq x
    | inr x =>
      change (p.map Sum.inl).map (Sum.elim A.edge (fun _ => e)) = _
      simpa [Option.map_map] using parent.symm

 theorem attachWidth_range (A : SourceEmbedding D F) (p : Option D.E) (e : F.E)
    (b : ℕ) (hb : 0<b) (hlen : F.length e=2*b)
    (fresh : e ∉ Set.range A.edge) (parent : F.parent e=p.map A.edge) (x : F.E) :
    x∈Set.range (A.attachWidth p e b hb hlen fresh parent).edge ↔
      x∈Set.range A.edge ∨ x=e := by
  constructor
  · rintro ⟨y,hy⟩
    cases y with
    | inl y => exact Or.inl ⟨y,hy⟩
    | inr y => exact Or.inr hy.symm
  · rintro (⟨y,hy⟩ | rfl)
    · exact ⟨.inl y,hy⟩
    · exact ⟨.inr 0,rfl⟩

end SourceEmbedding

/-- Only the root and already processed endpoints on the current side are
active. This excludes all right-side endpoints when starting the left side. -/
def Active (past : List α) (p : Option α) : Prop := p=none ∨ ∃e∈past, p=some e

def SourceBound {D F : OrderedBranchPacketData} (right : Bool) (w : F.E → ℕ)
    {a : ℕ} (f : AlphaIndexing D.graph a a) (A : SourceEmbedding D F) (past : List F.E) : Prop :=
  ∀ p : Option D.E, Active past (p.map A.edge) →
    orderedBranchMeasure right (f.vertex (D.tip p)) ≤ F.nonancestorLoad w past (p.map A.edge)

/-- One source-order step: numerical source ancestor sums alone imply the
port range, and all source-load invariants survive the actual graph join. -/
theorem sourceStep {D F : OrderedBranchPacketData} (right : Bool) (w : F.E → ℕ)
    {a : ℕ} (f : AlphaIndexing D.graph a a) (A : SourceEmbedding D F)
    (past : List F.E) (hbound : SourceBound right w f A past)
    (known : ∀x∈past, x∈Set.range A.edge) (e : F.E)
    (fresh : e∉Set.range A.edge) (hw : 0<w e) (hlen : F.length e=2*w e)
    (hparent : F.parent e=none ∨ ∃p∈past,F.parent e=some p)
    (hwidth : F.nonancestorLoad w past (some e)<w e) :
    ∃ (p : Option D.E) (hp : F.parent e=p.map A.edge),
      ∃ g : AlphaIndexing (D.attach p (2*w e) (by omega)).graph (a+w e) (a+w e),
        SourceBound right w g (A.attachWidth p e (w e) hw hlen fresh hp) (e::past) ∧
        orderedBranchMeasure (!right) (g.vertex none) =
          orderedBranchMeasure (!right) (f.vertex none) := by
  have epast : e∉past := fun h => fresh (known e h)
  obtain ⟨p,hp,hactive⟩ : ∃p : Option D.E,
      F.parent e=p.map A.edge ∧ Active past (p.map A.edge) := by
    rcases hparent with h | ⟨v,hv,h⟩
    · exact ⟨none,h,Or.inl rfl⟩
    · obtain ⟨d,hd⟩ := known v hv
      exact ⟨some d,by simpa [hd] using h,Or.inr ⟨v,hv,by simp [hd]⟩⟩
  have hload : F.nonancestorLoad w past (p.map A.edge) = F.nonancestorLoad w past (some e) := by
    rw [← hp]
    exact (nonancestorLoad_parent w past e epast).symm
  have hfit := lt_of_le_of_lt (hbound p hactive) (hload.trans_lt hwidth)
  obtain ⟨g,hold,hnew,hroot⟩ := D.joinSide right f p hw hfit
  let A' := A.attachWidth p e (w e) hw hlen fresh hp
  refine ⟨p,hp,g,?_,hroot⟩
  have hmap (q : Option D.E) : (q.map Sum.inl).map A'.edge = q.map A.edge := by
    cases q <;> rfl
  have oldactive (q : Option D.E) (h : Active (e::past) (q.map A.edge)) :
      Active past (q.map A.edge) := by
    rcases h with h | ⟨v,hv,h⟩
    · exact Or.inl h
    · rcases List.mem_cons.mp hv with rfl | hv
      · have he := Option.map_eq_some_iff.mp h
        obtain ⟨d,_,hd⟩ := he
        exact False.elim (fresh ⟨d,hd⟩)
      · exact Or.inr ⟨v,hv,h⟩
  have old (q : Option D.E) (h : Active (e::past) ((q.map Sum.inl).map A'.edge)) :
      orderedBranchMeasure right (g.vertex ((D.attach p (2*w e) (by omega)).tip (q.map Sum.inl))) ≤
      F.nonancestorLoad w (e::past) ((q.map Sum.inl).map A'.edge) := by
    rw [hold,hmap,A.fresh_tip_load w past fresh]
    have hh := hbound q (oldactive q (by simpa only [hmap] using h))
    omega
  intro q hq
  change orderedBranchMeasure right (g.vertex ((D.attach p (2*w e) (by omega)).tip q)) ≤
    F.nonancestorLoad w (e::past) (q.map A'.edge)
  cases q with
  | none => exact old none hq
  | some q =>
    cases q with
    | inl q => exact old (some q) hq
    | inr q =>
      have hq0 : q=(0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance q 0
      subst q
      change orderedBranchMeasure right (g.vertex ((D.attach p (2*w e) (by omega)).tip (some (.inr 0)))) ≤
        F.nonancestorLoad w (e::past) (some e)
      rw [hnew,nonancestorLoad_new,←hload]
      exact hbound p hactive

def sourceIndexCast {V : Type*} {G : SimpleGraph V} {a b : ℕ}
    (f : AlphaIndexing G a a) (h : a=b) : AlphaIndexing G b b := h ▸ f

@[simp] theorem sourceIndexCast_measure {V : Type*} {G : SimpleGraph V} {a b : ℕ}
    (f : AlphaIndexing G a a) (h : a=b) (right : Bool) (x : V) :
    orderedBranchMeasure right ((sourceIndexCast f h).vertex x) =
      orderedBranchMeasure right (f.vertex x) := by cases h; rfl

/-- Process an arbitrary supplied source edge order. The strict inequalities
are literal earlier-nonancestor sums in the original source tree, not tests
on a preselected labeling or a separate target representation. -/
theorem sourceSide {D F : OrderedBranchPacketData} (right : Bool) (w : F.E → ℕ)
    {a : ℕ} (f : AlphaIndexing D.graph a a) (A : SourceEmbedding D F)
    (past es : List F.E) (hbound : SourceBound right w f A past)
    (known : ∀x∈past, x∈Set.range A.edge)
    (fresh : ∀x∈es, x∉Set.range A.edge) (nodup : es.Nodup)
    (hw : ∀e∈es, 0<w e) (hlen : ∀e∈es, F.length e=2*w e)
    (tests : F.SideTests w past es) :
    ∃ (D' : OrderedBranchPacketData) (A' : SourceEmbedding D' F),
      ∃ g : AlphaIndexing D'.graph (a+(es.map w).sum) (a+(es.map w).sum),
        SourceBound right w g A' (es.reverse++past) ∧
        (∀x, x∈Set.range A'.edge ↔ x∈Set.range A.edge ∨ x∈es) ∧
        orderedBranchMeasure (!right) (g.vertex none) =
          orderedBranchMeasure (!right) (f.vertex none) := by
  induction es generalizing D a past with
  | nil => exact ⟨D,A,f,hbound,by simp,rfl⟩
  | cons e es ih =>
    have he := hw e (by simp)
    have hle := hlen e (by simp)
    have hfe := fresh e (by simp)
    obtain ⟨p,hp,g,hg,hroot⟩ := sourceStep right w f A past hbound known e hfe he hle tests.1 tests.2.1
    let D₁ := D.attach p (2*w e) (by omega)
    let A₁ := A.attachWidth p e (w e) he hle hfe hp
    have hrange (x) : x∈Set.range A₁.edge ↔ x∈Set.range A.edge ∨ x=e :=
      A.attachWidth_range p e (w e) he hle hfe hp x
    have hknown₁ : ∀x∈e::past, x∈Set.range A₁.edge := by
      intro x hx
      apply (hrange x).mpr
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr rfl
      · exact Or.inl (known x hx)
    have hfresh₁ : ∀x∈es, x∉Set.range A₁.edge := by
      intro x hx h
      rcases (hrange x).mp h with h | h
      · exact fresh x (by simp [hx]) h
      · subst x
        exact (List.nodup_cons.mp nodup).1 hx
    have hhw : ∀x∈es, 0<w x := fun x hx => hw x (by simp [hx])
    have hhl : ∀x∈es, F.length x=2*w x := fun x hx => hlen x (by simp [hx])
    obtain ⟨D',A',g',hb',hr',hroot'⟩ := ih g A₁ (e::past) hg hknown₁ hfresh₁
      (List.nodup_cons.mp nodup).2 hhw hhl tests.2.2
    have hsum : (a+w e)+(es.map w).sum = a+((e::es).map w).sum := by
      simp [Nat.add_assoc]
    let g'' := sourceIndexCast g' hsum
    refine ⟨D',A',g'',?_,?_,?_⟩
    · have hb'' : SourceBound right w g'' A' (es.reverse++e::past) := by
        simpa only [SourceBound,g'',sourceIndexCast_measure] using hb'
      simpa [List.reverse_cons,List.append_assoc] using hb''
    · intro x
      rw [hr',hrange]
      simp [or_assoc]
    · change orderedBranchMeasure (!right) ((sourceIndexCast g' hsum).vertex none) = _
      rw [sourceIndexCast_measure]
      exact hroot'.trans hroot

end OrderedBranchPacketData
end ExactPath
