import ExactPath.IntervalExperimentKernelAssembly

namespace ExactPath.IntervalExperiment.Kernel

/-- A small structural specification used only to combine checked rectangles. -/
def KeyTree.Every (p : Nat → Prop) : KeyTree → Prop
  | .nil => True
  | .node l key r => l.Every p ∧ p key ∧ r.Every p

theorem KeyTree.all_iff_every (t : KeyTree) (p : Nat → Bool) :
    t.all p=true ↔ t.Every (fun key => p key=true) := by
  induction t with
  | nil => simp [all,Every]
  | node l key r hl hr => simp [all,Every,hl,hr,Bool.and_eq_true, and_assoc]

theorem KeyTree.every_imp {t : KeyTree} {p q : Nat → Prop}
    (h : t.Every p) (hpq : ∀ key, p key → q key) : t.Every q := by
  induction t with
  | nil => trivial
  | node l key r hl hr => exact ⟨hl h.1, hpq key h.2.1, hr h.2.2⟩

theorem KeyTree.every_and {t : KeyTree} {p q : Nat → Prop} :
    t.Every (fun key => p key ∧ q key) ↔ t.Every p ∧ t.Every q := by
  induction t with
  | nil => simp [Every]
  | node l key r hl hr =>
    simp only [Every,hl,hr]
    constructor
    · rintro ⟨⟨hlp,hlq⟩,⟨hkp,hkq⟩,⟨hrp,hrq⟩⟩
      exact ⟨⟨hlp,hkp,hrp⟩,⟨hlq,hkq,hrq⟩⟩
    · rintro ⟨⟨hlp,hkp,hrp⟩,⟨hlq,hkq,hrq⟩⟩
      exact ⟨⟨hlp,hlq⟩,⟨hkp,hkq⟩,⟨hrp,hrq⟩⟩

theorem rectangle_outer_node {C : Nat → KeyTree} {n size key : Nat} {l r inner : KeyTree}
    (hl : closureRect C n size l inner=true)
    (hk : closureRect C n size (.node .nil key .nil) inner=true)
    (hr : closureRect C n size r inner=true) :
    closureRect C n size (.node l key r) inner=true := by
  simp only [closureRect,KeyTree.all,Bool.true_and,Bool.and_true] at *
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hl,hk⟩,hr⟩

theorem rectangle_inner_node {C : Nat → KeyTree} {n size key : Nat} {outer l r : KeyTree}
    (hl : closureRect C n size outer l=true)
    (hk : closureRect C n size outer (.node .nil key .nil)=true)
    (hr : closureRect C n size outer r=true) :
    closureRect C n size outer (.node l key r)=true := by
  simp only [closureRect,KeyTree.all_iff_every,List.all_eq_true] at *
  have hall := KeyTree.every_and.mpr ⟨hl,KeyTree.every_and.mpr ⟨hk,hr⟩⟩
  apply KeyTree.every_imp hall
  intro a ha cut hc
  exact ⟨ha.1 cut hc,(ha.2.1 cut hc).2.1,ha.2.2 cut hc⟩

theorem rectangle_inner_nil (C : Nat → KeyTree) (n size : Nat) (outer : KeyTree) :
    closureRect C n size outer .nil=true := by
  simp only [closureRect,KeyTree.all_iff_every,List.all_eq_true]
  induction outer with
  | nil => trivial
  | node l key r hl hr => exact ⟨hl,fun _ _ => trivial,hr⟩

theorem closure_of_rectangles {C : Nat → KeyTree} {n : Nat}
    (h : ∀ size, 0<size → size<n → closureRect C n size (C (n-size)) (C size)=true) :
    closureCheck C n=true := by
  unfold closureCheck
  apply List.all_eq_true.mpr
  intro size hs
  have hslt : size<n := List.mem_range.mp (List.mem_of_mem_drop hs)
  have hspos : 0<size := by
    cases n with
    | zero => simp at hslt
    | succ k =>
      simp only [List.range_succ_eq_map,List.drop_succ_cons,List.drop_zero,
        List.mem_map] at hs
      obtain ⟨j,_,rfl⟩ := hs
      omega
  exact h size hspos hslt

end ExactPath.IntervalExperiment.Kernel
