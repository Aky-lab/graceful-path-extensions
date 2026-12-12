import ExactPath.Basic
import ExactPath.FiniteReportGraphData
import Mathlib.Data.List.NodupEquivFin

/-! Kernel-checkable literal graph certificates for the finite regression reports.
The data are the actual endpoint ranks, sorted by edge length. They are not
execution receipts. `valid` checks each endpoint bound and each edge length;
`covered` additionally checks every vertex is incident to an actual edge. -/
namespace ExactPath.FiniteReport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

@[simp] theorem distance_eq_dist (a b : ℕ) : distance a b=Nat.dist a b := by
  rfl

theorem mergeFuel_perm {α : Type} (le : α → α → Bool) (k : ℕ) (xs ys : List α) :
    (mergeFuel le k xs ys).Perm (xs++ys) := by
  induction k generalizing xs ys with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    cases xs with
    | nil => simp [mergeFuel]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeFuel]
      | cons y ys =>
        simp only [mergeFuel]
        split
        · exact (ih xs (y::ys)).cons x
        · exact ((ih (x::xs) ys).cons y).trans List.perm_middle.symm

theorem sortFuel_perm {α : Type} (le : α → α → Bool) (k : ℕ) (xs : List α) :
    (sortFuel le k xs).Perm xs := by
  induction k generalizing xs with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    simp only [sortFuel]
    split
    · exact List.Perm.refl _
    · exact (mergeFuel_perm _ _ _ _).trans (by
        simpa only [List.take_append_drop] using
          (ih (xs.take (xs.length/2))).append (ih (xs.drop (xs.length/2))))

theorem sort_perm {α : Type} (le : α → α → Bool) (xs : List α) :
    (sort le xs).Perm xs := sortFuel_perm le 32 xs

@[simp] theorem mem_sort {α : Type} (le : α → α → Bool) (xs : List α) (v : α) :
    v∈sort le xs ↔ v∈xs := (sort_perm le xs).mem_iff

namespace GraphFixture

theorem vertexMask_mem (xs : List ℕ) (v : ℕ) :
    (vertexMask xs).testBit v=true ↔ v∈xs := by
  induction xs with
  | nil => simp [vertexMask]
  | cons x xs ih =>
    simp only [vertexMask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,List.mem_cons,ih]
    exact or_congr eq_comm Iff.rfl

theorem validRows_get {es : List (ℕ × ℕ)} {n d : ℕ} (h : validRows n d es=true)
    (i : Fin es.length) :
    (es.get i).1≤n ∧ (es.get i).2≤n ∧ Nat.dist (es.get i).1 (es.get i).2=d+i.val := by
  induction es generalizing d with
  | nil => exact Fin.elim0 i
  | cons e es ih =>
    simp only [validRows,Bool.and_eq_true,decide_eq_true_eq,distance_eq_dist] at h
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using h.1
    · have hh := ih h.2 j
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

def edge (F : GraphFixture) (i : Fin F.edges.length) : Sym2 (Fin (F.edges.length+1)) :=
  s(⟨(F.edges.get i).1 % (F.edges.length+1),Nat.mod_lt _ (by omega)⟩,
    ⟨(F.edges.get i).2 % (F.edges.length+1),Nat.mod_lt _ (by omega)⟩)

def graph (F : GraphFixture) : SimpleGraph (Fin (F.edges.length+1)) :=
  SimpleGraph.fromEdgeSet (Set.range F.edge)

theorem edge_length (F : GraphFixture) (h : F.valid=true) (i : Fin F.edges.length) :
    edgeLength Fin.val (F.edge i)=i.val+1 := by
  have hh := validRows_get h i
  simp only [edge,edgeLength_mk,Nat.mod_eq_of_lt (show (F.edges.get i).1<F.edges.length+1 by omega),
    Nat.mod_eq_of_lt (show (F.edges.get i).2<F.edges.length+1 by omega)]
  omega

theorem edge_mem (F : GraphFixture) (h : F.valid=true) (i : Fin F.edges.length) :
    F.edge i ∈ F.graph.edgeSet := by
  rw [graph,SimpleGraph.edgeSet_fromEdgeSet]
  refine ⟨⟨i,rfl⟩,?_⟩
  have hd := F.edge_length h i
  intro he
  rcases Sym2.isDiag_iff_proj_eq.mp he with he
  have hn : edgeLength Fin.val (F.edge i)=0 := by
    have he := congrArg Fin.val he
    change Nat.dist _ _=0
    rw [he,Nat.dist_self]
  omega

theorem edge_injective (F : GraphFixture) (h : F.valid=true) : Function.Injective F.edge := by
  intro i j hij
  have hi := F.edge_length h i
  have hj := F.edge_length h j
  rw [hij] at hi
  apply Fin.ext
  omega

noncomputable def edgeEquiv (F : GraphFixture) (h : F.valid=true) :
    Fin F.edges.length ≃ F.graph.edgeSet :=
  Equiv.ofBijective (fun i => ⟨F.edge i,F.edge_mem h i⟩) ⟨
    fun _ _ he => F.edge_injective h (congrArg Subtype.val he),by
      rintro ⟨e,he⟩
      rw [graph,SimpleGraph.edgeSet_fromEdgeSet] at he
      obtain ⟨i,hi⟩ := he.1
      exact ⟨i,Subtype.ext hi⟩⟩

/-- Every accepted certificate gives a genuine simple-graph graceful labeling. -/
noncomputable def labeling (F : GraphFixture) (h : F.valid=true) : GracefulLabeling F.graph F.edges.length where
  label := Equiv.refl _
  colors := (F.edgeEquiv h).symm
  edge_length e := by
    obtain ⟨i,rfl⟩ := (F.edgeEquiv h).surjective e
    simpa only [Equiv.symm_apply_apply,Equiv.refl_apply] using F.edge_length h i

theorem graceful (F : GraphFixture) (h : F.valid=true) : Graceful F.graph :=
  ⟨F.edges.length,⟨F.labeling h⟩⟩

/-- The separately checked coverage claim is not inferred merely from gracefulness. -/
theorem no_isolated (F : GraphFixture) (h : F.valid=true) (hc : F.covered=true)
    (v : Fin (F.edges.length+1)) : ∃ w, F.graph.Adj v w := by
  have hm : vertexMask F.endpoints=2^(F.edges.length+1)-1 := of_decide_eq_true hc
  have hv : v.val ∈ F.endpoints := (vertexMask_mem _ _).mp (by
    rw [hm,Nat.testBit_two_pow_sub_one]; exact decide_eq_true v.isLt)
  obtain ⟨e,he,hev⟩ := List.mem_flatMap.mp hv
  have hev : v.val=e.1 ∨ v.val=e.2 := by simpa using hev
  obtain ⟨i,hi⟩ := List.get_of_mem he
  simp only [List.get_eq_getElem] at hi
  have hm := F.edge_mem h i
  have hb := validRows_get h i
  have h1 : ((F.edges.get i).1 % (F.edges.length+1))=(F.edges.get i).1 := Nat.mod_eq_of_lt (by omega)
  have h2 : ((F.edges.get i).2 % (F.edges.length+1))=(F.edges.get i).2 := Nat.mod_eq_of_lt (by omega)
  rcases hev with hv | hv
  · refine ⟨⟨e.2,by simpa only [←hi,List.get_eq_getElem] using Nat.lt_succ_of_le hb.2.1⟩,?_⟩
    change s(v,⟨e.2,_⟩) ∈ F.graph.edgeSet
    convert hm using 1
    simp only [edge,h1,h2]
    congr 1 <;> apply Fin.ext <;> simp [hi,hv]
  · refine ⟨⟨e.1,by simpa only [←hi,List.get_eq_getElem] using Nat.lt_succ_of_le hb.1⟩,?_⟩
    apply SimpleGraph.Adj.symm
    change s(⟨e.1,_⟩,v) ∈ F.graph.edgeSet
    convert hm using 1
    simp only [edge,h1,h2]
    congr 1 <;> apply Fin.ext <;> simp [hi,hv]

noncomputable def alphaLabeling (F : GraphFixture) (h : F.valid=true)
    (cut : ℕ) (hc : F.crossed cut=true) : AlphaLabeling F.graph F.edges.length where
  toGracefulLabeling := F.labeling h
  cut := cut
  cut_le := by simpa [crossed] using (Bool.and_eq_true_iff.mp hc).1
  cross := by
    intro x y hxy
    obtain ⟨⟨i,hi⟩,_⟩ := hxy
    have hm := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).2) _ (List.get_mem F.edges i)
    have hb := validRows_get h i
    have he : F.edge i=s(x,y) := hi
    have h1 := Nat.mod_eq_of_lt (show (F.edges.get i).1<F.edges.length+1 by omega)
    have h2 := Nat.mod_eq_of_lt (show (F.edges.get i).2<F.edges.length+1 by omega)
    have hm := of_decide_eq_true hm
    rcases Sym2.eq_iff.mp he with he | he
    · have hx := congrArg Fin.val he.1
      have hy := congrArg Fin.val he.2
      simp only [edge,h1,h2] at hx hy
      change (x.val<cut ∧ cut≤y.val) ∨ (y.val<cut ∧ cut≤x.val)
      simpa [←hx,←hy] using hm
    · have hx := congrArg Fin.val he.1
      have hy := congrArg Fin.val he.2
      simp only [edge,h1,h2] at hx hy
      change (x.val<cut ∧ cut≤y.val) ∨ (y.val<cut ∧ cut≤x.val)
      simpa [←hx,←hy,or_comm] using hm

end GraphFixture
end ExactPath.FiniteReport
