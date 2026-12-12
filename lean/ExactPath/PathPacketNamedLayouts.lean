import ExactPath.PathPacketBoundaryNested
import ExactPath.QuotientPacketReindex

namespace ExactPath.QuotientPacket
open ExactPath.PathPacketBoundary

variable {h : ℕ} {Q : SimpleGraph (Fin (h+1))} {r : Fin (h+1)}

/-- Fixing the named packet orders leaves only finitely many band choices,
endpoint choices, and bijections of the actual quotient edges to vacancies. -/
instance finite_fixedOrder_schemes (E : RootedEdgeEncoding Q r)
    (order : Fin (h+1) → ℕ) : Finite {S : NestedPathScheme E // S.order=order} := by
  classical
  let code (S : {S : NestedPathScheme E // S.order=order}) :=
    (S.val.firstLow,S.val.entry,S.val.exitPort,S.val.assignment)
  apply Finite.of_injective code
  intro x y hh
  rcases x with ⟨x,hx⟩
  rcases y with ⟨y,hy⟩
  rcases x with ⟨ox,hox,lx,ex,xx,ax⟩
  rcases y with ⟨oy,hoy,ly,ey,xy,ay⟩
  change (lx,ex,xx,ax)=(ly,ey,xy,ay) at hh
  simp only [Prod.mk.injEq] at hh
  rcases hh with ⟨hl,he,hx',ha⟩
  dsimp only at hx hy
  have ho : ox=oy := hx.trans hy.symm
  cases ho; cases hl; cases he; cases hx'; cases ha
  rfl

/-- A layout of the SAME named quotient: `depth` places its named vertices in
nested-pair positions. The scheme keeps each named packet's prescribed order.
Every pair permutation, band orientation, endpoint incidence and edge-to-vacancy
bijection is included, with no graceful quotient-labeling assumption. -/
def NamedPathLayout (E : RootedEdgeEncoding Q r) (order : Fin (h+1) → ℕ) :=
  Σ depth : Equiv.Perm (Fin (h+1)),
    {S : NestedPathScheme (E.transport (quotientIso Q depth).symm) //
      S.order=fun j => order (depth.symm j)}

instance (E : RootedEdgeEncoding Q r) (order : Fin (h+1) → ℕ) :
    Finite (NamedPathLayout E order) := by
  unfold NamedPathLayout
  infer_instance

namespace NamedPathLayout
variable (E : RootedEdgeEncoding Q r) (order : Fin (h+1) → ℕ)

def Feasible (layout : NamedPathLayout E order) (a : ℕ) : Prop :=
  ∃ R,(layout.2.val.grow a).Feasible R

/-- Changing pair placements does not change the named quotient graph. -/
def namedQuotientIso (layout : NamedPathLayout E order) :
    reindexedQuotient Q layout.1 ≃g Q := quotientIso Q layout.1

/-- Exhaustive eventual dichotomy over every layout of one fixed named quotient,
not just a finite selection with depth positions fixed in advance. -/
theorem all_layouts_all_or_none :
    Eventually (fun a => ∃ layout : NamedPathLayout E order,Feasible E order layout a) ∨
      Eventually (fun a => ¬∃ layout : NamedPathLayout E order,Feasible E order layout a) := by
  classical
  letI := Fintype.ofFinite (NamedPathLayout E order)
  have hh := eventually_finite_union
    (Finset.univ.toList : List (NamedPathLayout E order))
    (Feasible E order) (fun layout _ => layout.2.val.grow_eventually_all_or_none)
  simpa using hh

/-- Every explicitly supplied pair permutation and every admissible nested
scheme at that placement is one of the quantified named layouts. -/
theorem contains_every_placement (depth : Equiv.Perm (Fin (h+1)))
    (S : NestedPathScheme (E.transport (quotientIso Q depth).symm))
    (hs : S.order=fun j => order (depth.symm j)) (a : ℕ) :
    (∃ R,(S.grow a).Feasible R) →
      ∃ layout : NamedPathLayout E order,Feasible E order layout a := by
  exact fun hh => ⟨⟨depth,S,hs⟩,hh⟩

end NamedPathLayout
end ExactPath.QuotientPacket
