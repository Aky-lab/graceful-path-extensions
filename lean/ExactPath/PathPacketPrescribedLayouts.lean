import ExactPath.PathPacketAllLayoutsDecision

namespace ExactPath.QuotientPacket
open ExactPath.PathPacketBoundary

variable {h : ℕ} {Q : SimpleGraph (Fin (h+1))} {r : Fin (h+1)}
  (E : RootedEdgeEncoding Q r) (order : Fin (h+1) → ℕ)
  (ho : ∀ i,2≤order i) (port : Fin (h+1) → Fin (h+1) → Bool)

/-- `port u v` fixes the endpoint at the old named vertex `u` used by its
incident edge to `v`. Only actual incidences are tested. -/
def NamedPathLayout.PrescribedEnds (l : NamedPathLayout E order) : Prop :=
  ∀ j (hj : j≠l.1 r),
    l.2.val.entry j=port (l.1.symm j) (E.parent (l.1.symm j)) ∧
    l.2.val.exitPort j hj=port (E.parent (l.1.symm j)) (l.1.symm j)

namespace LayoutCode

def respectsEnds (c : LayoutCode Q) : Bool :=
  decide (∀ j, j≠c.1 r →
    c.2.2.1 j=port (c.1.symm j) (E.parent (c.1.symm j)) ∧
    c.2.2.2.1 j=port (E.parent (c.1.symm j)) (c.1.symm j))

theorem respectsEnds_iff (c : LayoutCode Q) :
    respectsEnds E port c=true ↔
      NamedPathLayout.PrescribedEnds E order port (layout E order ho c) := by
  simp only [respectsEnds,decide_eq_true_eq]
  rfl

variable [DecidableRel Q.Adj]

/-- Exhaustive finite test with every actual endpoint incidence held fixed. -/
def decidePrescribed (a : ℕ) : Bool :=
  decide (∃ c : LayoutCode Q, respectsEnds E port c=true ∧
    ((scheme E order ho c).grow a).toScheme.decideFeasible=true)

/-- Exhaustive eventual test with the same fixed endpoint incidence data. -/
def decidePrescribedEventual : Bool :=
  decide (∃ c : LayoutCode Q, respectsEnds E port c=true ∧
    (scheme E order ho c).affineFamily.decideEventual (List.finRange (h+1))=true)

omit [DecidableRel Q.Adj] in
private theorem feasible_conversion {E' : RootedEdgeEncoding Q r}
    (S : NestedPathScheme E') (R : ℤ) : S.Feasible R ↔ S.toScheme.Feasible R := by
  exact exists_congr (S.realizes_iff R)

theorem decidePrescribed_eq_true_iff (a : ℕ) :
    decidePrescribed E order ho port a=true ↔
      ∃ l : NamedPathLayout E order, l.PrescribedEnds E order port ∧
        l.Feasible E order a := by
  simp only [decidePrescribed,decide_eq_true_eq,respectsEnds_iff E order ho port,
    PathPacketScheme.decideFeasible_eq_true_iff]
  constructor
  · rintro ⟨c,hc,R,hR⟩
    exact ⟨layout E order ho c,hc,R,(feasible_conversion _ R).mpr hR⟩
  · rintro ⟨l,hl,R,hR⟩
    obtain ⟨c,rfl⟩ := layout_surjective E order ho l
    exact ⟨c,hl,R,(feasible_conversion _ R).mp hR⟩

private theorem finite_eventually_exists {α : Type*} [Fintype α]
    (P : α → ℕ → Prop)
    (hd : ∀ c,Eventually (P c) ∨ Eventually (fun a => ¬P c a)) :
    Eventually (fun a => ∃ c,P c a) ↔ ∃ c,Eventually (P c) := by
  classical
  constructor
  · intro he
    by_contra hn
    push Not at hn
    have hh := (eventually_forall_list (Finset.univ.toList : List α)
      (fun c a => ¬P c a)).mpr (fun c _ => (hd c).resolve_left (hn c))
    have hall : Eventually (fun a => ∀ c,¬P c a) := by simpa using hh
    obtain ⟨N,hN⟩ := eventually_and he hall
    obtain ⟨⟨c,hc⟩,ha⟩ := hN N le_rfl
    exact ha c hc
  · rintro ⟨c,hc⟩
    exact eventually_mono hc (fun _ hp => ⟨c,hp⟩)

private theorem eventually_const_and (A : Prop) (P : ℕ → Prop) :
    (A ∧ Eventually P) ↔ Eventually (fun a => A ∧ P a) := by
  constructor
  · rintro ⟨hA,hP⟩
    exact eventually_mono hP (fun _ hh => ⟨hA,hh⟩)
  · rintro ⟨N,hN⟩
    exact ⟨(hN N le_rfl).1,N,fun a ha => (hN a ha).2⟩

theorem decidePrescribedEventual_eq_true_iff :
    decidePrescribedEventual E order ho port=true ↔
      Eventually (fun a => ∃ l : NamedPathLayout E order,
        l.PrescribedEnds E order port ∧ l.Feasible E order a) := by
  simp only [decidePrescribedEventual,decide_eq_true_eq,respectsEnds_iff E order ho port]
  have he (c : LayoutCode Q) :
      (scheme E order ho c).affineFamily.decideEventual (List.finRange (h+1))=true ↔
      Eventually (fun a => NamedPathLayout.Feasible E order (layout E order ho c) a) := by
    rw [AffinePathFamily.decideEventual_eq_true_iff _ _ List.mem_finRange]
    simp only [NamedPathLayout.Feasible,layout,←NestedPathScheme.grow_feasible_iff]
    rfl
  simp_rw [he,eventually_const_and]
  let P (c : LayoutCode Q) (a : ℕ) :=
    NamedPathLayout.PrescribedEnds E order port (layout E order ho c) ∧
    NamedPathLayout.Feasible E order (layout E order ho c) a
  have hd (c : LayoutCode Q) : Eventually (P c) ∨ Eventually (fun a => ¬P c a) := by
    by_cases hc : NamedPathLayout.PrescribedEnds E order port (layout E order ho c)
    · rcases (scheme E order ho c).grow_eventually_all_or_none with hy | hn
      · exact Or.inl (eventually_mono hy (fun _ hh => ⟨hc,hh⟩))
      · exact Or.inr (eventually_mono hn (fun _ hh hp => hh hp.2))
    · exact Or.inr ⟨0,fun _ _ hp => hc hp.1⟩
  change (∃ c,Eventually (P c)) ↔ _
  rw [←finite_eventually_exists P hd]
  have hp : (fun a => ∃ c,P c a) = (fun a => ∃ l : NamedPathLayout E order,
      l.PrescribedEnds E order port ∧ l.Feasible E order a) := by
    funext a
    apply propext
    constructor
    · rintro ⟨c,hc⟩; exact ⟨layout E order ho c,hc⟩
    · rintro ⟨l,hl⟩
      obtain ⟨c,rfl⟩ := layout_surjective E order ho l
      exact ⟨c,hl⟩
  rw [hp]

/-- Fixed-incidence exhaustive answers stabilize, including negative answers. -/
theorem decidePrescribed_stabilizes :
    Eventually (fun a => decidePrescribed E order ho port a =
      decidePrescribedEventual E order ho port) := by
  classical
  let P (c : LayoutCode Q) (a : ℕ) :=
    respectsEnds E port c=true ∧ ∃ R, (scheme E order ho c).grow a |>.Feasible R
  have hd (c : LayoutCode Q) : Eventually (P c) ∨ Eventually (fun a => ¬P c a) := by
    by_cases hc : respectsEnds E port c=true
    · rcases (scheme E order ho c).grow_eventually_all_or_none with hy | hn
      · exact Or.inl (eventually_mono hy (fun _ hh => ⟨hc,hh⟩))
      · exact Or.inr (eventually_mono hn (fun _ hh hp => hh hp.2))
    · exact Or.inr ⟨0,fun _ _ hp => hc hp.1⟩
  have hf (a : ℕ) : (∃ c,P c a) ↔ decidePrescribed E order ho port a=true := by
    simp only [decidePrescribed,decide_eq_true_eq,
      PathPacketScheme.decideFeasible_eq_true_iff]
    exact exists_congr (fun c => and_congr_right (fun _ =>
      exists_congr (fun R => feasible_conversion _ R)))
  by_cases ht : decidePrescribedEventual E order ho port=true
  · have hh := (decidePrescribedEventual_eq_true_iff E order ho port).mp ht
    exact eventually_mono hh (fun a ha => by
      rw [ht]; exact (decidePrescribed_eq_true_iff E order ho port a).mpr ha)
  · have hn (c : LayoutCode Q) : Eventually (fun a => ¬P c a) := by
      apply (hd c).resolve_left
      intro hc
      apply ht
      apply (decidePrescribedEventual_eq_true_iff E order ho port).mpr
      apply eventually_mono hc
      intro a ha
      exact (decidePrescribed_eq_true_iff E order ho port a).mp ((hf a).mp ⟨c,ha⟩)
    have hall := (eventually_forall_list (Finset.univ.toList : List (LayoutCode Q))
      (fun c a => ¬P c a)).mpr (fun c _ => hn c)
    apply eventually_mono hall
    intro a ha
    rw [Bool.eq_false_iff.mpr ht,Bool.eq_false_iff]
    intro hp
    obtain ⟨c,hc⟩ := (hf a).mpr hp
    exact ha c (by simp) hc

end LayoutCode
end ExactPath.QuotientPacket
