import ExactPath.OrderedBranchSourceTheorem

/-! The exact one-unit root deficit permits weak right-side inequalities
outside the root branch of the central edge. -/
noncomputable section
namespace ExactPath.OrderedBranchPacketData
attribute [local instance] Classical.propDecidable

def rightSlack (F : OrderedBranchPacketData) (c : F.E) (p : Option F.E) : ℕ :=
  if F.TipAncestor c p then 0 else 1

 theorem rightSlack_parent (F : OrderedBranchPacketData) (c e : F.E) (hne : e≠c) :
    F.rightSlack c (some e)=F.rightSlack c (F.parent e) := by
  have h := tipAncestor_parent (F:=F) hne.symm
  unfold rightSlack
  split_ifs <;> simp_all only [TipAncestor]

 def SourceRightBound {D F : OrderedBranchPacketData} (c : F.E) (w : F.E → ℕ)
    {a : ℕ} (f : AlphaIndexing D.graph a a) (A : SourceEmbedding D F) (past : List F.E) : Prop :=
  ∀ p : Option D.E, Active past (p.map A.edge) →
    orderedBranchMeasure true (f.vertex (D.tip p)) + F.rightSlack c (p.map A.edge) ≤
      F.nonancestorLoad w past (p.map A.edge)

def RightSideTests (F : OrderedBranchPacketData) (c : F.E) (w : F.E → ℕ) :
    List F.E → List F.E → Prop
  | _, [] => True
  | past,e::es => (F.parent e=none ∨ ∃p∈past,F.parent e=some p) ∧
      F.nonancestorLoad w past (some e)<w e+F.rightSlack c (some e) ∧
      F.RightSideTests c w (e::past) es

theorem sourceRightStep {D F : OrderedBranchPacketData} (c : F.E) (w : F.E → ℕ)
    {a : ℕ} (f : AlphaIndexing D.graph a a) (A : SourceEmbedding D F)
    (past : List F.E) (hbound : SourceRightBound c w f A past)
    (known : ∀x∈past, x∈Set.range A.edge) (e : F.E) (hne : e≠c)
    (fresh : e∉Set.range A.edge) (hw : 0<w e) (hlen : F.length e=2*w e)
    (hparent : F.parent e=none ∨ ∃p∈past,F.parent e=some p)
    (hwidth : F.nonancestorLoad w past (some e)<w e+F.rightSlack c (some e)) :
    ∃ (p : Option D.E) (hp : F.parent e=p.map A.edge),
      ∃ g : AlphaIndexing (D.attach p (2*w e) (by omega)).graph (a+w e) (a+w e),
        SourceRightBound c w g (A.attachWidth p e (w e) hw hlen fresh hp) (e::past) ∧
        orderedBranchMeasure false (g.vertex none) =
          orderedBranchMeasure false (f.vertex none) := by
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
  have hslack : F.rightSlack c (some e)=F.rightSlack c (p.map A.edge) := by
    rw [←hp]
    exact F.rightSlack_parent c e hne
  have hfit : orderedBranchMeasure true (f.vertex (D.tip p))<w e := by
    have hb := hbound p hactive
    rw [hload] at hb
    rw [hslack] at hwidth
    omega
  obtain ⟨g,hold,hnew,hroot⟩ := D.joinSide true f p hw hfit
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
      orderedBranchMeasure true (g.vertex ((D.attach p (2*w e) (by omega)).tip (q.map Sum.inl))) + F.rightSlack c ((q.map Sum.inl).map A'.edge) ≤
      F.nonancestorLoad w (e::past) ((q.map Sum.inl).map A'.edge) := by
    rw [hold,hmap,A.fresh_tip_load w past fresh]
    have hh := hbound q (oldactive q (by simpa only [hmap] using h))
    omega
  intro q hq
  change orderedBranchMeasure true (g.vertex ((D.attach p (2*w e) (by omega)).tip q)) + F.rightSlack c (q.map A'.edge) ≤
    F.nonancestorLoad w (e::past) (q.map A'.edge)
  cases q with
  | none => exact old none hq
  | some q =>
    cases q with
    | inl q => exact old (some q) hq
    | inr q =>
      have hq0 : q=(0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance q 0
      subst q
      change orderedBranchMeasure true (g.vertex ((D.attach p (2*w e) (by omega)).tip (some (.inr 0)))) + F.rightSlack c (some e) ≤
        F.nonancestorLoad w (e::past) (some e)
      rw [hnew,nonancestorLoad_new,←hload,hslack]
      exact hbound p hactive

theorem sourceRightSide {D F : OrderedBranchPacketData} (c : F.E) (w : F.E → ℕ)
    {a : ℕ} (f : AlphaIndexing D.graph a a) (A : SourceEmbedding D F)
    (past es : List F.E) (hbound : SourceRightBound c w f A past)
    (known : ∀x∈past, x∈Set.range A.edge)
    (fresh : ∀x∈es, x∉Set.range A.edge) (nodup : es.Nodup)
    (hne : ∀e∈es,e≠c) (hw : ∀e∈es, 0<w e) (hlen : ∀e∈es, F.length e=2*w e)
    (tests : F.RightSideTests c w past es) :
    ∃ (D' : OrderedBranchPacketData) (A' : SourceEmbedding D' F),
      ∃ g : AlphaIndexing D'.graph (a+(es.map w).sum) (a+(es.map w).sum),
        SourceRightBound c w g A' (es.reverse++past) ∧
        (∀x, x∈Set.range A'.edge ↔ x∈Set.range A.edge ∨ x∈es) ∧
        orderedBranchMeasure false (g.vertex none) =
          orderedBranchMeasure false (f.vertex none) := by
  induction es generalizing D a past with
  | nil => exact ⟨D,A,f,hbound,by simp,rfl⟩
  | cons e es ih =>
    have he := hw e (by simp)
    have hle := hlen e (by simp)
    have hfe := fresh e (by simp)
    obtain ⟨p,hp,g,hg,hroot⟩ := sourceRightStep c w f A past hbound known e (hne e (by simp)) hfe he hle tests.1 tests.2.1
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
      (List.nodup_cons.mp nodup).2 (fun e he => hne e (by simp [he])) hhw hhl tests.2.2
    have hsum : (a+w e)+(es.map w).sum = a+((e::es).map w).sum := by
      simp [Nat.add_assoc]
    let g'' := sourceIndexCast g' hsum
    refine ⟨D',A',g'',?_,?_,?_⟩
    · have hb'' : SourceRightBound c w g'' A' (es.reverse++e::past) := by
        simpa only [SourceRightBound,g'',sourceIndexCast_measure] using hb'
      simpa [List.reverse_cons,List.append_assoc] using hb''
    · intro x
      rw [hr',hrange]
      simp [or_assoc]
    · change orderedBranchMeasure false ((sourceIndexCast g' hsum).vertex none) = _
      rw [sourceIndexCast_measure]
      exact hroot'.trans hroot

end ExactPath.OrderedBranchPacketData
