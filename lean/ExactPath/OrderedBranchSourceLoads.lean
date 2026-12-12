import ExactPath.OrderedBranchSourceAncestors

namespace ExactPath
namespace OrderedBranchPacketData
attribute [local instance] Classical.propDecidable

/-- Ancestor incidence at an original source endpoint; the root has no
incoming ancestral edges. -/
def TipAncestor (F : OrderedBranchPacketData) (e : F.E) : Option F.E → Prop
  | none => False
  | some p => F.Ancestor e p

noncomputable def nonancestorLoad (F : OrderedBranchPacketData) (w : F.E → ℕ)
    (past : List F.E) (p : Option F.E) : ℕ := by
  classical
  exact ((past.filter (fun e => ¬F.TipAncestor e p)).map w).sum

@[simp] theorem nonancestorLoad_nil (F : OrderedBranchPacketData) (w : F.E → ℕ)
    (p : Option F.E) : F.nonancestorLoad w [] p = 0 := by simp [nonancestorLoad]

 theorem nonancestorLoad_cons (F : OrderedBranchPacketData) (w : F.E → ℕ)
    (e : F.E) (past : List F.E) (p : Option F.E) :
    F.nonancestorLoad w (e::past) p =
      (if F.TipAncestor e p then 0 else w e) + F.nonancestorLoad w past p := by
  classical
  by_cases h : F.TipAncestor e p <;> simp [nonancestorLoad,h]

 theorem ancestor_self (F : OrderedBranchPacketData) (e : F.E) : F.Ancestor e e := .refl

 theorem tipAncestor_parent {F : OrderedBranchPacketData} {x e : F.E} (hne : x≠e) :
    F.Ancestor x e ↔ F.TipAncestor x (F.parent e) := by
  constructor
  · intro h
    rcases h.cases_head with he | ⟨p,hp,hpath⟩
    · exact False.elim (hne he.symm)
    · rw [hp]
      exact hpath
  · intro h
    cases hp : F.parent e with
    | none => simp [hp,TipAncestor] at h
    | some p =>
      have hh : F.Ancestor x p := by simpa [hp,TipAncestor] using h
      exact hh.head hp

 theorem nonancestorLoad_parent {F : OrderedBranchPacketData} (w : F.E → ℕ)
    (past : List F.E) (e : F.E) (fresh : e ∉ past) :
    F.nonancestorLoad w past (some e) = F.nonancestorLoad w past (F.parent e) := by
  classical
  unfold nonancestorLoad
  congr 2
  apply List.filter_congr
  intro x hx
  have hne : x≠e := by intro h; subst x; exact fresh hx
  have hh : F.TipAncestor x (some e) ↔ F.TipAncestor x (F.parent e) := tipAncestor_parent hne
  by_cases h : F.TipAncestor x (some e)
  · have h' := hh.mp h
    simp [h,h']
  · have h' := (not_congr hh).mp h
    simp [h,h']

@[simp] theorem nonancestorLoad_new {F : OrderedBranchPacketData} (w : F.E → ℕ)
    (past : List F.E) (e : F.E) :
    F.nonancestorLoad w (e::past) (some e) = F.nonancestorLoad w past (some e) := by
  rw [nonancestorLoad_cons]
  simp [TipAncestor,ancestor_self]

/-- Source formulation of parent-before-child order and the exact strict
width inequalities. `past` contains only this side's earlier source edges. -/
def SideTests (F : OrderedBranchPacketData) (w : F.E → ℕ) : List F.E → List F.E → Prop
  | _, [] => True
  | past, e::es =>
      (F.parent e=none ∨ ∃ p∈past, F.parent e=some p) ∧
      F.nonancestorLoad w past (some e) < w e ∧ F.SideTests w (e::past) es

namespace SourceEmbedding
variable {D F : OrderedBranchPacketData}

 theorem fresh_tip_load (A : SourceEmbedding D F) (w : F.E → ℕ)
    (past : List F.E) {e : F.E} (fresh : e ∉ Set.range A.edge) (p : Option D.E) :
    F.nonancestorLoad w (e::past) (p.map A.edge) =
      w e + F.nonancestorLoad w past (p.map A.edge) := by
  rw [nonancestorLoad_cons]
  have h : ¬F.TipAncestor e (p.map A.edge) := by
    cases p with
    | none => simp [TipAncestor]
    | some p => exact A.fresh_not_ancestor fresh p
  simp [h]

end SourceEmbedding
end OrderedBranchPacketData
end ExactPath
