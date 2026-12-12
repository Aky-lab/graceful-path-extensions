import ExactPath.ClassIndexChainPaths

namespace ExactPath

/-- Reverse both class orders, interchanging index and deficit. -/
def AlphaIndexing.reverseClasses {V : Type*} {G : SimpleGraph V} {a b : ℕ}
    (f : AlphaIndexing G a b) : AlphaIndexing G a b where
  nonempty := f.nonempty
  vertex := f.vertex.trans (Fin.revPerm.sumCongr Fin.revPerm)
  colors := f.colors.trans Fin.revPerm
  cross := by
    intro x y h
    simpa using f.cross h
  edge_sum := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hc := f.cross (show G.Adj x y from he)
      have hs := f.edge_sum ⟨s(x,y), he⟩
      have hb := (f.colors ⟨s(x,y), he⟩).isLt
      simp only [edgeSum_mk] at hs ⊢
      cases hx : f.vertex x <;> cases hy : f.vertex y <;>
        simp_all [classIndex, Fin.revPerm_apply, Fin.val_rev] <;> omega

@[simp] theorem reverseClasses_index {V : Type*} {G : SimpleGraph V} {a b : ℕ}
    (f : AlphaIndexing G a b) (x : V) :
    classIndex (f.reverseClasses.vertex x) = classDeficit (f.vertex x) := by
  cases h : f.vertex x <;> simp [AlphaIndexing.reverseClasses, h, classIndex, classDeficit] <;> omega

@[simp] theorem reverseClasses_deficit {V : Type*} {G : SimpleGraph V} {a b : ℕ}
    (f : AlphaIndexing G a b) (x : V) :
    classDeficit (f.reverseClasses.vertex x) = classIndex (f.vertex x) := by
  cases h : f.vertex x <;> simp [AlphaIndexing.reverseClasses, h, classIndex, classDeficit] <;> omega

/-- Balanced appending changes every old deficit by the new width. -/
theorem chainVertex_balanced_old_deficit {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {a b : ℕ} (f : AlphaIndexing G a a)
    (g : AlphaIndexing H b b) (x : V) :
    classDeficit (chainVertex f g (.inl x)) = classDeficit (f.vertex x) + b := by
  cases h : f.vertex x with
  | inl i => simp [chainVertex, h, classDeficit]; have := i.isLt; omega
  | inr i => simp [chainVertex, h, classDeficit]; have := i.isLt; omega

/-- A new actual path with `2*b` vertices adds `2*b` edges, counting
its bridge. All old indices and all old deficit shifts are retained. -/
theorem orderedBranch_append {V : Type*} {G : SimpleGraph V} {a b : ℕ}
    (f : AlphaIndexing G a a) (r : V) (hb : 0 < b)
    (hfit : classDeficit (f.vertex r) < b) :
    ∃ F : AlphaIndexing
      (bridgeGraph G (SimpleGraph.pathGraph (2*b)) r (pathFirst (by omega)))
      (a+b) (a+b),
      (∀ x, classIndex (F.vertex (.inl x)) = classIndex (f.vertex x)) ∧
      (∀ x, classDeficit (F.vertex (.inl x)) = classDeficit (f.vertex x)+b) ∧
      classDeficit (F.vertex (.inr (pathLast (by omega)))) = classDeficit (f.vertex r) := by
  let t := classDeficit (f.vertex r)
  have ht : AllowedPathEndpoint (2*b) t := by constructor <;> dsimp [t] <;> omega
  have hp := exists_path_ports (2*b) t ht
  have hsize : (2*b+1)/2=b := by omega
  have hsize' : (2*b)/2=b := by omega
  rw [hsize, hsize'] at hp
  obtain ⟨g, hin, _, hout⟩ := hp
  have build (q : AlphaIndexing (SimpleGraph.pathGraph (2*b)) b b)
      (hi : classIndex (q.vertex (pathFirst ht.pos)) = t)
      (ho : classDeficit (q.vertex (pathLast ht.pos)) = t)
      (hc : (f.vertex r).isLeft ≠ (q.vertex (pathFirst ht.pos)).isLeft) :
      ∃ F : AlphaIndexing
        (bridgeGraph G (SimpleGraph.pathGraph (2*b)) r (pathFirst (by omega)))
        (a+b) (a+b),
        (∀ x, classIndex (F.vertex (.inl x)) = classIndex (f.vertex x)) ∧
        (∀ x, classDeficit (F.vertex (.inl x)) = classDeficit (f.vertex x)+b) ∧
        classDeficit (F.vertex (.inr (pathLast (by omega)))) = t := by
    let F := f.append q r (pathFirst ht.pos) hc hi.symm
    refine ⟨F, ?_, ?_, ?_⟩
    · exact fun x => chainVertex_left_index f q x
    · exact fun x => chainVertex_balanced_old_deficit f q x
    · exact (f.append_deficit q r (pathFirst ht.pos) (pathLast ht.pos) hc hi.symm).trans ho
  by_cases hc : (f.vertex r).isLeft ≠ (g.vertex (pathFirst ht.pos)).isLeft
  · exact build g hin hout hc
  · apply build g.swapClasses (by simpa using hin) (by simpa using hout)
    rw [swapClasses_color]
    cases h₁ : (f.vertex r).isLeft <;>
      cases h₂ : (g.vertex (pathFirst ht.pos)).isLeft <;> simp_all

/-- Prepending is appending in reversed class orders. -/
theorem orderedBranch_prepend {V : Type*} {G : SimpleGraph V} {a b : ℕ}
    (f : AlphaIndexing G a a) (r : V) (hb : 0 < b)
    (hfit : classIndex (f.vertex r) < b) :
    ∃ F : AlphaIndexing
      (bridgeGraph G (SimpleGraph.pathGraph (2*b)) r (pathFirst (by omega)))
      (a+b) (a+b),
      (∀ x, classDeficit (F.vertex (.inl x)) = classDeficit (f.vertex x)) ∧
      (∀ x, classIndex (F.vertex (.inl x)) = classIndex (f.vertex x)+b) ∧
      classIndex (F.vertex (.inr (pathLast (by omega)))) = classIndex (f.vertex r) := by
  obtain ⟨F, hi, hd, ht⟩ := orderedBranch_append f.reverseClasses r hb (by simpa using hfit)
  refine ⟨F.reverseClasses, ?_, ?_, ?_⟩
  · simpa using hi
  · simpa using hd
  · simpa using ht

end ExactPath
