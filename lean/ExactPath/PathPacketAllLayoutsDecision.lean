import ExactPath.PathPacketNamedLayouts
import ExactPath.PathPacketEventualDecision

namespace ExactPath.QuotientPacket
open ExactPath.PathPacketBoundary

variable {h : ℕ} {Q : SimpleGraph (Fin (h+1))} {r : Fin (h+1)}

/-- The data fields of rooted transport, with an executable implementation. -/
def executableTransport (E : RootedEdgeEncoding Q r) (d : Equiv.Perm (Fin (h+1))) :
    RootedEdgeEncoding (reindexedQuotient Q d) (d r) where
  parent j := d (E.parent (d.symm j))
  rank j := E.rank (d.symm j)
  rank_injective := (E.transport (quotientIso Q d).symm).rank_injective
  root_rank := (E.transport (quotientIso Q d).symm).root_rank
  parent_root := (E.transport (quotientIso Q d).symm).parent_root
  parent_lt := (E.transport (quotientIso Q d).symm).parent_lt
  adj_iff := (E.transport (quotientIso Q d).symm).adj_iff

/-- A finite executable code covers all named placements, band orientations,
endpoint choices, and bijections of actual edges to vacancies. The unused root
exit bit is harmless duplication. -/
abbrev LayoutCode (Q : SimpleGraph (Fin (h+1))) :=
  Equiv.Perm (Fin (h+1)) × (Fin (h+1) → Bool) × (Fin (h+1) → Bool) ×
    (Fin (h+1) → Bool) × (Q.edgeSet ≃ Fin h)

namespace LayoutCode
variable (E : RootedEdgeEncoding Q r) (order : Fin (h+1) → ℕ)
  (ho : ∀ i,2≤order i)

def scheme (c : LayoutCode Q) : NestedPathScheme (executableTransport E c.1) where
  order j := order (c.1.symm j)
  order_ge_two j := ho (c.1.symm j)
  firstLow := c.2.1
  entry := c.2.2.1
  exitPort j _ := c.2.2.2.1 j
  assignment := (quotientIso Q c.1).mapEdgeSet.trans c.2.2.2.2

def layout (c : LayoutCode Q) : NamedPathLayout E order :=
  ⟨c.1, scheme E order ho c,rfl⟩

theorem layout_surjective : Function.Surjective (layout E order ho) := by
  classical
  rintro ⟨d,S,hs⟩
  let exits (i : Fin (h+1)) : Bool := if hi : i≠d r then S.exitPort i hi else false
  let a : Q.edgeSet ≃ Fin h := (quotientIso Q d).mapEdgeSet.symm.trans S.assignment
  refine ⟨(d,S.firstLow,S.entry,exits,a),?_⟩
  change Sigma.mk d _ = Sigma.mk d _
  apply congrArg (Sigma.mk d)
  apply Subtype.ext
  rcases S with ⟨os,hos,fl,en,ex,as⟩
  dsimp only at hs
  subst os
  simp only [scheme,exits,a]
  congr 1
  · funext i hi
    simp [hi]
  · apply Equiv.ext
    intro e
    exact congrArg as ((quotientIso Q d).mapEdgeSet.symm_apply_apply e)

variable [DecidableRel Q.Adj]

/-- Automatic enumeration. No list of layouts or witness is supplied as input. -/
def enumerate : Finset (LayoutCode Q) := Finset.univ

@[simp] theorem mem_enumerate (c : LayoutCode Q) : c∈enumerate (Q:=Q) := by
  simp [enumerate]

/-- Decide whether at least one layout realizes the prescribed common growth. -/
def decideAny (a : ℕ) : Bool :=
  decide (∃ c : LayoutCode Q, ((scheme E order ho c).grow a).toScheme.decideFeasible=true)

/-- Decide eventual feasibility over every placement of the named quotient. -/
def decideAnyEventual : Bool :=
  decide (∃ c : LayoutCode Q,
    (scheme E order ho c).affineFamily.decideEventual (List.finRange (h+1))=true)

omit [DecidableRel Q.Adj] in
private theorem feasible_toScheme {E' : RootedEdgeEncoding Q r}
    (S : NestedPathScheme E') (R : ℤ) : S.Feasible R ↔ S.toScheme.Feasible R := by
  exact exists_congr (S.realizes_iff R)

theorem decideAny_eq_true_iff (a : ℕ) :
    decideAny E order ho a=true ↔
      ∃ l : NamedPathLayout E order,NamedPathLayout.Feasible E order l a := by
  simp only [decideAny,decide_eq_true_eq,PathPacketScheme.decideFeasible_eq_true_iff]
  constructor
  · rintro ⟨c,R,hR⟩
    exact ⟨layout E order ho c,R,(feasible_toScheme _ R).mpr hR⟩
  · rintro ⟨l,R,hR⟩
    obtain ⟨c,rfl⟩ := layout_surjective E order ho l
    exact ⟨c,R,(feasible_toScheme _ R).mp hR⟩

private theorem eventually_exists_iff {α : Type*} [Fintype α]
    (P : α → ℕ → Prop)
    (hd : ∀ c, Eventually (P c) ∨ Eventually (fun a => ¬P c a)) :
    Eventually (fun a => ∃ c,P c a) ↔ ∃ c,Eventually (P c) := by
  classical
  constructor
  · intro he
    by_contra hn
    push Not at hn
    have hall : Eventually (fun a => ∀ c,¬P c a) := by
      have hh := (eventually_forall_list (Finset.univ.toList : List α)
        (fun c a => ¬P c a)).mpr (fun c _ => (hd c).resolve_left (hn c))
      simpa using hh
    obtain ⟨N,hN⟩ := eventually_and he hall
    obtain ⟨⟨c,hc⟩,ha⟩ := hN N le_rfl
    exact ha c hc
  · rintro ⟨c,hc⟩
    exact eventually_mono hc (fun _ hp => ⟨c,hp⟩)

theorem decideAnyEventual_eq_true_iff :
    decideAnyEventual E order ho=true ↔
      Eventually (fun a => ∃ l : NamedPathLayout E order,
        NamedPathLayout.Feasible E order l a) := by
  simp only [decideAnyEventual,decide_eq_true_eq]
  have hc (c : LayoutCode Q) :
      (scheme E order ho c).affineFamily.decideEventual (List.finRange (h+1))=true ↔
        Eventually (fun a => NamedPathLayout.Feasible E order (layout E order ho c) a) := by
    rw [AffinePathFamily.decideEventual_eq_true_iff _ _ List.mem_finRange]
    simp only [NamedPathLayout.Feasible,layout,←NestedPathScheme.grow_feasible_iff]
    rfl
  simp_rw [hc]
  have hd (c : LayoutCode Q) :
      Eventually (fun a => NamedPathLayout.Feasible E order (layout E order ho c) a) ∨
      Eventually (fun a => ¬NamedPathLayout.Feasible E order (layout E order ho c) a) :=
    (scheme E order ho c).grow_eventually_all_or_none
  rw [←eventually_exists_iff _ hd]
  have hp : (fun a => ∃ c : LayoutCode Q,
      NamedPathLayout.Feasible E order (layout E order ho c) a) =
      (fun a => ∃ l : NamedPathLayout E order,NamedPathLayout.Feasible E order l a) := by
    funext a
    apply propext
    constructor
    · rintro ⟨c,hc⟩
      exact ⟨layout E order ho c,hc⟩
    · rintro ⟨l,hl⟩
      obtain ⟨c,rfl⟩ := layout_surjective E order ho l
      exact ⟨c,hl⟩
  rw [hp]

/-- A negative computed answer means every named layout eventually fails,
not merely that one fixed depth placement fails. -/
theorem decideAnyEventual_eq_false_iff :
    decideAnyEventual E order ho=false ↔
      Eventually (fun a => ¬∃ l : NamedPathLayout E order,
        NamedPathLayout.Feasible E order l a) := by
  constructor
  · intro hf
    apply (NamedPathLayout.all_layouts_all_or_none E order).resolve_left
    intro hp
    have ht := (decideAnyEventual_eq_true_iff E order ho).mpr hp
    simp [hf] at ht
  · intro hn
    apply Bool.eq_false_iff.mpr
    intro ht
    have hp := (decideAnyEventual_eq_true_iff E order ho).mp ht
    obtain ⟨N,hN⟩ := eventually_and hn hp
    exact (hN N le_rfl).1 (hN N le_rfl).2

end LayoutCode
end ExactPath.QuotientPacket
