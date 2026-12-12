import ExactPath.TipGapFiniteOrderEnumeration
import ExactPath.TipGapFiniteMoveCertificate

namespace ExactPath.TipGap.Finite
open RegularGap

@[simp] theorem tableFunction_label {n : ℕ} {G : SimpleGraph (Fin (n+1))}
    (f : GracefulLabeling G n) {t : List (Fin (n+1))} (ht : List.ofFn f.label=t) :
    tableFunction t=f.label := by rw [← ht,tableFunction_ofFn]

def firstRecords {n : ℕ} (p : ParentCode n) (r : Fin (n+1)) :
    List (List (Fin (n+1)) × ℕ) :=
  (countedTables p).flatMap fun t =>
    ((List.range (n+2)).filter (fun h => (firstInventory p r (tableFunction t) h).Nodup)).map
      (fun h => (t,h))

def sequentialTables {n : ℕ} (p : ParentCode n) (r : Fin (n+1)) : List (List (Fin (n+1))) :=
  (countedTables p).filter fun t => (List.range (n+2)).any fun h => (List.range (n+3)).any fun s =>
    decide ((firstInventory p r (tableFunction t) h).Nodup ∧
      (finalInventory p r (tableFunction t) (fun v => openRank s (openRank h v)) (openRank s h) s).Nodup)

def jointTablesFor {n : ℕ} (p : ParentCode n) (r : Fin (n+1))
    (R : ℕ → ℕ → Prop) [DecidableRel R] : List (List (Fin (n+1))) :=
  (countedTables p).filter fun t => (List.range (n+3)).any fun x => (List.range (n+3)).any fun y =>
    decide (R x y ∧ (finalInventory p r (tableFunction t) (openTwo x y) x y).Nodup)

abbrev jointTables {n : ℕ} (p : ParentCode n) (r : Fin (n+1)) :=
  jointTablesFor p r (fun x y => x≠y)
abbrev adjacentTables {n : ℕ} (p : ParentCode n) (r : Fin (n+1)) :=
  jointTablesFor p r (fun x y => Nat.dist x y=1)

theorem firstRecords_complete {n : ℕ} (hn : 1≤n) {p : ParentCode n} (hp : GoodParent p)
    (r : Fin (n+1)) (f : GracefulLabeling (codeGraph p) n) (h : Fin (n+2))
    (F : GracefulLabeling (codeGraph (appendParent p r)) (n+1))
    (hF : ∀ v, (F.label v).val=firstNat f.label h v) :
    (List.ofFn f.label,h.val)∈firstRecords p r := by
  apply List.mem_flatMap.mpr
  refine ⟨List.ofFn f.label,countedTables_complete hn hp f,List.mem_map.mpr ⟨h.val,?_,rfl⟩⟩
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr h.isLt,?_⟩
  apply decide_eq_true
  rw [tableFunction_ofFn]
  exact (first_iff_graceful hp r f.label h).mpr ⟨F,hF⟩

theorem firstRecords_sound {n : ℕ} {p : ParentCode n} (hp : GoodParent p)
    (r : Fin (n+1)) {record : List (Fin (n+1)) × ℕ} (ht : record∈firstRecords p r) :
    ∃ f : GracefulLabeling (codeGraph p) n, ∃ h : Fin (n+2),
      record=(List.ofFn f.label,h.val) ∧
        ∃ F : GracefulLabeling (codeGraph (appendParent p r)) (n+1),
          ∀ v, (F.label v).val=firstNat f.label h v := by
  obtain ⟨t,htable,hmap⟩ := List.mem_flatMap.mp ht
  obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hmap
  obtain ⟨hb,hgood⟩ := List.mem_filter.mp hh
  obtain ⟨f,hf⟩ := countedTables_sound hp htable
  let hfin : Fin (n+2) := ⟨h,List.mem_range.mp hb⟩
  refine ⟨f,hfin,?_,?_⟩
  · change (t,h)=(List.ofFn f.label,h)
    rw [hf]
  · apply (first_iff_graceful hp r f.label hfin).mp
    have hh := of_decide_eq_true hgood
    simpa only [tableFunction_label f hf] using hh

theorem sequentialTables_complete {n : ℕ} (hn : 1≤n) {p : ParentCode n} (hp : GoodParent p)
    (r : Fin (n+1)) (f : GracefulLabeling (codeGraph p) n) (h : Fin (n+2)) (t : Fin (n+3))
    (F : GracefulLabeling (codeGraph (appendParent p r)) (n+1))
    (H : GracefulLabeling (codeGraph (finalCode p r)) (n+2))
    (hF : ∀ v, (F.label v).val=firstNat f.label h v)
    (hH : ∀ v, (H.label v).val=extend (fun w => openRank t (firstNat f.label h w)) t v) :
    List.ofFn f.label∈sequentialTables p r := by
  apply List.mem_filter.mpr
  refine ⟨countedTables_complete hn hp f,?_⟩
  apply List.any_eq_true.mpr
  refine ⟨h.val,List.mem_range.mpr h.isLt,List.any_eq_true.mpr ⟨t.val,List.mem_range.mpr t.isLt,?_⟩⟩
  apply decide_eq_true
  rw [tableFunction_ofFn]
  exact (sequential_iff_graceful hp r f.label h t).mpr ⟨F,H,hF,hH⟩

theorem sequentialTables_sound {n : ℕ} {p : ParentCode n} (hp : GoodParent p)
    (r : Fin (n+1)) {t : List (Fin (n+1))} (ht : t∈sequentialTables p r) :
    ∃ f : GracefulLabeling (codeGraph p) n, List.ofFn f.label=t ∧
      ∃ h : Fin (n+2), ∃ s : Fin (n+3),
        ∃ F : GracefulLabeling (codeGraph (appendParent p r)) (n+1),
          ∃ H : GracefulLabeling (codeGraph (finalCode p r)) (n+2),
            (∀ v, (F.label v).val=firstNat f.label h v) ∧
            (∀ v, (H.label v).val=extend (fun w => openRank s (firstNat f.label h w)) s v) := by
  obtain ⟨ht,hs⟩ := List.mem_filter.mp ht
  obtain ⟨h,hb,hs⟩ := List.any_eq_true.mp hs
  obtain ⟨s,sb,hgood⟩ := List.any_eq_true.mp hs
  obtain ⟨f,hf⟩ := countedTables_sound hp ht
  let hfin : Fin (n+2) := ⟨h,List.mem_range.mp hb⟩
  let sfin : Fin (n+3) := ⟨s,List.mem_range.mp sb⟩
  refine ⟨f,hf,hfin,sfin,?_⟩
  apply (sequential_iff_graceful hp r f.label hfin sfin).mp
  simpa only [tableFunction_label f hf] using of_decide_eq_true hgood

theorem jointTablesFor_complete {n : ℕ} (hn : 1≤n) {p : ParentCode n} (hp : GoodParent p)
    (r : Fin (n+1)) (R : ℕ → ℕ → Prop) [DecidableRel R]
    (f : GracefulLabeling (codeGraph p) n) (x y : Fin (n+3)) (hr : R x y) (hxy : x≠y)
    (H : GracefulLabeling (codeGraph (finalCode p r)) (n+2))
    (hH : ∀ v, (H.label v).val=jointNat f.label x y v) :
    List.ofFn f.label∈jointTablesFor p r R := by
  apply List.mem_filter.mpr
  refine ⟨countedTables_complete hn hp f,?_⟩
  apply List.any_eq_true.mpr
  refine ⟨x.val,List.mem_range.mpr x.isLt,List.any_eq_true.mpr ⟨y.val,List.mem_range.mpr y.isLt,?_⟩⟩
  apply decide_eq_true
  rw [tableFunction_ofFn]
  exact ⟨hr,(joint_iff_graceful hp r f.label x y hxy).mpr ⟨H,hH⟩⟩

theorem jointTablesFor_sound {n : ℕ} {p : ParentCode n} (hp : GoodParent p)
    (r : Fin (n+1)) (R : ℕ → ℕ → Prop) [DecidableRel R] (hne : ∀ x y, R x y → x≠y)
    {t : List (Fin (n+1))} (ht : t∈jointTablesFor p r R) :
    ∃ f : GracefulLabeling (codeGraph p) n, List.ofFn f.label=t ∧
      ∃ x y : Fin (n+3), R x y ∧
        ∃ H : GracefulLabeling (codeGraph (finalCode p r)) (n+2),
          ∀ v, (H.label v).val=jointNat f.label x y v := by
  obtain ⟨ht,hs⟩ := List.mem_filter.mp ht
  obtain ⟨x,hx,hs⟩ := List.any_eq_true.mp hs
  obtain ⟨y,hy,hgood⟩ := List.any_eq_true.mp hs
  obtain ⟨hr,hgood⟩ := of_decide_eq_true hgood
  obtain ⟨f,hf⟩ := countedTables_sound hp ht
  let xf : Fin (n+3) := ⟨x,List.mem_range.mp hx⟩
  let yf : Fin (n+3) := ⟨y,List.mem_range.mp hy⟩
  have hxy : xf≠yf := fun h => hne x y hr (congrArg Fin.val h)
  refine ⟨f,hf,xf,yf,hr,?_⟩
  apply (joint_iff_graceful hp r f.label xf yf hxy).mp
  simpa only [tableFunction_label f hf] using hgood

end ExactPath.TipGap.Finite
