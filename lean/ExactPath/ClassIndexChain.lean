import ExactPath.IndexLabeling
import ExactPath.BlockJoin

namespace ExactPath
universe u v

/-- Concatenate each color class separately, retaining every vertex. -/
def chainPalette (a b c d : ℕ) :
    ((Fin a ⊕ Fin b) ⊕ (Fin c ⊕ Fin d)) ≃ (Fin (a+c) ⊕ Fin (b+d)) :=
  (Equiv.sumSumSumComm _ _ _ _).trans (finSumFinEquiv.sumCongr finSumFinEquiv)

@[simp] theorem chainPalette_ll {a b c d} (i : Fin a) :
    chainPalette a b c d (.inl (.inl i)) = .inl (Fin.castAdd c i) := rfl
@[simp] theorem chainPalette_lr {a b c d} (i : Fin b) :
    chainPalette a b c d (.inl (.inr i)) = .inr (Fin.castAdd d i) := rfl
@[simp] theorem chainPalette_rl {a b c d} (i : Fin c) :
    chainPalette a b c d (.inr (.inl i)) = .inl (Fin.natAdd a i) := rfl
@[simp] theorem chainPalette_rr {a b c d} (i : Fin d) :
    chainPalette a b c d (.inr (.inr i)) = .inr (Fin.natAdd b i) := rfl

variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
variable {a b c d : ℕ}

def chainVertex (f : AlphaIndexing G a b) (g : AlphaIndexing H c d) :
    (V ⊕ W) ≃ (Fin (a+c) ⊕ Fin (b+d)) :=
  (f.vertex.sumCongr g.vertex).trans (chainPalette a b c d)

@[simp] theorem chainVertex_left_color (f : AlphaIndexing G a b)
    (g : AlphaIndexing H c d) (x : V) :
    (chainVertex f g (.inl x)).isLeft = (f.vertex x).isLeft := by
  cases h : f.vertex x <;> simp [chainVertex, h]
@[simp] theorem chainVertex_right_color (f : AlphaIndexing G a b)
    (g : AlphaIndexing H c d) (x : W) :
    (chainVertex f g (.inr x)).isLeft = (g.vertex x).isLeft := by
  cases h : g.vertex x <;> simp [chainVertex, h]
@[simp] theorem chainVertex_left_index (f : AlphaIndexing G a b)
    (g : AlphaIndexing H c d) (x : V) :
    classIndex (chainVertex f g (.inl x)) = classIndex (f.vertex x) := by
  cases h : f.vertex x <;> simp [chainVertex, h, classIndex]

 theorem chain_inner_sum (f : AlphaIndexing G a b) (g : AlphaIndexing H c d)
    (e : G.edgeSet) :
    edgeSum (fun x => classIndex (chainVertex f g x)) (e.val.map Sum.inl) =
      (f.colors e).val := by
  rw [← f.edge_sum e]
  induction e.val using Sym2.inductionOn with
  | _ x y => simp

 theorem chain_outer_sum (f : AlphaIndexing G a b) (g : AlphaIndexing H c d)
    (e : H.edgeSet) :
    edgeSum (fun x => classIndex (chainVertex f g x)) (e.val.map Sum.inr) =
      a+b+(g.colors e).val := by
  rw [← g.edge_sum e]
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hc := g.cross (show H.Adj x y from he)
    cases hx : g.vertex x <;> cases hy : g.vertex y <;>
      simp_all [chainVertex, classIndex, edgeSum_mk] <;> omega

noncomputable def chainColors (f : AlphaIndexing G a b) (g : AlphaIndexing H c d)
    (r : V) (w : W) :
    (bridgeGraph G H r w).edgeSet ≃ Fin ((a+c)+(b+d)-1) :=
  (bridgeEdgeEquiv G H r w).symm.trans
    (((f.colors.sumCongr (Equiv.optionCongr g.colors)).trans blockColorEquiv).trans
      (finCongr (by have := f.nonempty; have := g.nonempty; omega)))

 theorem chainColors_apply (f : AlphaIndexing G a b) (g : AlphaIndexing H c d)
    (r : V) (w : W) (e : G.edgeSet ⊕ Option H.edgeSet) :
    (chainColors f g r w (bridgeEdge G H r w e)).val =
      (blockColor ((f.colors.sumCongr (Equiv.optionCongr g.colors)) e)).val := by
  change (blockColor ((f.colors.sumCongr (Equiv.optionCongr g.colors))
    ((bridgeEdgeEquiv G H r w).symm ((bridgeEdgeEquiv G H r w) e)))).val = _
  rw [Equiv.symm_apply_apply]

/-- Exact interval join: the outgoing deficit matches the incoming index.
No class-size positivity is assumed beyond the actual ports, so singleton pieces are included. -/
noncomputable def AlphaIndexing.chainJoin (f : AlphaIndexing G a b)
    (g : AlphaIndexing H c d) (r : V) (w : W)
    (i : Fin a) (j : Fin d) (hr : f.vertex r = .inl i) (hw : g.vertex w = .inr j)
    (matchPort : a-1-i.val = j.val) : AlphaIndexing (bridgeGraph G H r w) (a+c) (b+d) where
  nonempty := by have := f.nonempty; omega
  vertex := chainVertex f g
  colors := chainColors f g r w
  cross := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => simpa using f.cross (by simpa using h)
      | inr y =>
        obtain ⟨rfl, rfl⟩ := (bridgeGraph_adj_cross G H r w x y).mp h
        simp [hr, hw]
    | inr x =>
      cases y with
      | inl y =>
        obtain ⟨rfl, rfl⟩ := (bridgeGraph_adj_cross' G H r w x y).mp h
        simp [hr, hw]
      | inr y => simpa using g.cross (by simpa using h)
  edge_sum := by
    intro e
    obtain ⟨tag, rfl⟩ := (bridgeEdge_bijective G H r w).2 e
    rw [chainColors_apply]
    cases tag with
    | inl e => exact chain_inner_sum f g e
    | inr e =>
      cases e with
      | none =>
        simp [bridgeEdge, chainVertex, hr, hw, classIndex, blockColor]
        have := i.isLt
        omega
      | some e =>
        change edgeSum _ (e.val.map Sum.inr) = (g.colors e).val + (a+b-1+1)
        rw [chain_outer_sum]
        have := f.nonempty
        omega

/-- Join with either orientation of the two colors. The bridge sum is checked
against the one missing boundary color. -/
noncomputable def AlphaIndexing.chainJoinOfSum (f : AlphaIndexing G a b)
    (g : AlphaIndexing H c d) (r : V) (w : W)
    (opposite : (f.vertex r).isLeft ≠ (g.vertex w).isLeft)
    (bridge : classIndex (chainVertex f g (.inl r)) +
      classIndex (chainVertex f g (.inr w)) = a+b-1) :
    AlphaIndexing (bridgeGraph G H r w) (a+c) (b+d) where
  nonempty := by have := f.nonempty; omega
  vertex := chainVertex f g
  colors := chainColors f g r w
  cross := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => simpa using f.cross (by simpa using h)
      | inr y =>
        obtain ⟨rfl, rfl⟩ := (bridgeGraph_adj_cross G H r w x y).mp h
        simpa using opposite
    | inr x =>
      cases y with
      | inl y =>
        obtain ⟨rfl, rfl⟩ := (bridgeGraph_adj_cross' G H r w x y).mp h
        simpa using opposite.symm
      | inr y => simpa using g.cross (by simpa using h)
  edge_sum := by
    intro e
    obtain ⟨tag, rfl⟩ := (bridgeEdge_bijective G H r w).2 e
    rw [chainColors_apply]
    cases tag with
    | inl e => exact chain_inner_sum f g e
    | inr e =>
      cases e with
      | none => exact bridge
      | some e =>
        change edgeSum _ (e.val.map Sum.inr) = (g.colors e).val + (a+b-1+1)
        rw [chain_outer_sum]
        have := f.nonempty
        omega

/-- Interchange the two color classes without changing any edge sum. -/
def AlphaIndexing.swapClasses (f : AlphaIndexing G a b) : AlphaIndexing G b a where
  nonempty := by have := f.nonempty; omega
  vertex := f.vertex.trans (Equiv.sumComm _ _)
  colors := f.colors.trans (finCongr (by omega))
  cross := by
    intro x y h
    have hc := f.cross h
    cases hx : f.vertex x <;> cases hy : f.vertex y <;> simp_all
  edge_sum := by
    intro e
    have hs := f.edge_sum e
    rcases e with ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      cases hx : f.vertex x <;> cases hy : f.vertex y <;>
        simpa [classIndex, hx, hy] using hs

/-- Deficit measured within the port's own color class. -/
def classDeficit {a b : ℕ} : Fin a ⊕ Fin b → ℕ
  | .inl i => a-1-i.val
  | .inr i => b-1-i.val

@[simp] theorem swapClasses_index (f : AlphaIndexing G a b) (x : V) :
    classIndex (f.swapClasses.vertex x) = classIndex (f.vertex x) := by
  cases h : f.vertex x <;> simp [AlphaIndexing.swapClasses, h, classIndex]
@[simp] theorem swapClasses_deficit (f : AlphaIndexing G a b) (x : V) :
    classDeficit (f.swapClasses.vertex x) = classDeficit (f.vertex x) := by
  cases h : f.vertex x <;> simp [AlphaIndexing.swapClasses, h, classDeficit]
@[simp] theorem swapClasses_color (f : AlphaIndexing G a b) (x : V) :
    (f.swapClasses.vertex x).isLeft = !(f.vertex x).isLeft := by
  cases h : f.vertex x <;> simp [AlphaIndexing.swapClasses, h]

@[simp] theorem chainVertex_right_deficit (f : AlphaIndexing G a b)
    (g : AlphaIndexing H c d) (x : W) :
    classDeficit (chainVertex f g (.inr x)) = classDeficit (g.vertex x) := by
  cases h : g.vertex x <;> simp [chainVertex, h, classDeficit] <;> omega

/-- Color-independent form of the class-index matching rule. -/
noncomputable def AlphaIndexing.append (f : AlphaIndexing G a b)
    (g : AlphaIndexing H c d) (r : V) (w : W)
    (opposite : (f.vertex r).isLeft ≠ (g.vertex w).isLeft)
    (matchPort : classDeficit (f.vertex r) = classIndex (g.vertex w)) :
    AlphaIndexing (bridgeGraph G H r w) (a+c) (b+d) :=
  f.chainJoinOfSum g r w opposite (by
    cases hr : f.vertex r with
    | inl i =>
      cases hw : g.vertex w with
      | inl j => simp [hr, hw] at opposite
      | inr j =>
        simp [hr, hw, classDeficit, classIndex] at matchPort
        simp [chainVertex, hr, hw, classIndex]
        have := i.isLt
        omega
    | inr i =>
      cases hw : g.vertex w with
      | inl j =>
        simp [hr, hw, classDeficit, classIndex] at matchPort
        simp [chainVertex, hr, hw, classIndex]
        have := i.isLt
        omega
      | inr j => simp [hr, hw] at opposite)

/-- Appending a piece leaves its outgoing deficit exactly equal to its local
one. Consequently the same theorem iterates with no growing-offset condition. -/
@[simp] theorem AlphaIndexing.append_deficit (f : AlphaIndexing G a b)
    (g : AlphaIndexing H c d) (r : V) (w x : W)
    (opposite : (f.vertex r).isLeft ≠ (g.vertex w).isLeft)
    (matchPort : classDeficit (f.vertex r) = classIndex (g.vertex w)) :
    classDeficit ((f.append g r w opposite matchPort).vertex (.inr x)) =
      classDeficit (g.vertex x) := chainVertex_right_deficit f g x

/-- Necessity is proved from the edge occupying the missing boundary sum, not
from an assumed numbering of the bridge. -/
theorem chainJoin_necessary (f : AlphaIndexing G a b) (g : AlphaIndexing H c d)
    (r : V) (w : W) (i : Fin a) (j : Fin d)
    (hr : f.vertex r = .inl i) (hw : g.vertex w = .inr j)
    (F : AlphaIndexing (bridgeGraph G H r w) (a+c) (b+d))
    (layout : F.vertex = chainVertex f g) : a-1-i.val = j.val := by
  have hf := f.nonempty
  have hg := g.nonempty
  let k : Fin ((a+c)+(b+d)-1) := ⟨a+b-1, by omega⟩
  obtain ⟨e, he⟩ := F.colors.surjective k
  have hs := F.edge_sum e
  rw [layout, he] at hs
  change edgeSum (fun x => classIndex (chainVertex f g x)) e.val = a+b-1 at hs
  obtain ⟨tag, rfl⟩ := (bridgeEdge_bijective G H r w).2 e
  cases tag with
  | inl e =>
    change edgeSum _ (e.val.map Sum.inl) = _ at hs
    rw [chain_inner_sum] at hs
    have := (f.colors e).isLt
    omega
  | inr e =>
    cases e with
    | none =>
      simp only [bridgeEdge, edgeSum_mk] at hs
      simp [chainVertex, hr, hw, classIndex] at hs
      have := i.isLt
      omega
    | some e =>
      change edgeSum _ (e.val.map Sum.inr) = _ at hs
      rw [chain_outer_sum] at hs
      omega

/-- Exact characterization for two consecutive class intervals. Iterating the
construction joins an arbitrary finite chain. -/
theorem chainJoin_iff (f : AlphaIndexing G a b) (g : AlphaIndexing H c d)
    (r : V) (w : W) (i : Fin a) (j : Fin d)
    (hr : f.vertex r = .inl i) (hw : g.vertex w = .inr j) :
    (∃ F : AlphaIndexing (bridgeGraph G H r w) (a+c) (b+d),
      F.vertex = chainVertex f g) ↔ a-1-i.val = j.val := by
  constructor
  · rintro ⟨F, hF⟩
    exact chainJoin_necessary f g r w i j hr hw F hF
  · intro hm
    exact ⟨f.chainJoin g r w i j hr hw hm, rfl⟩

/-- A side arm of `d` edges has endpoint-class width `d/2+1`; using the same
junction endpoint on both sides therefore reflects the incoming index. -/
theorem sideArm_deficit (d t : ℕ) : (d/2+1)-1-t = d/2-t := by omega

/-- The affine recurrence is exact whenever the incoming index fits the class. -/
theorem sideArm_recurrence {d t s : ℕ} (ht : t ≤ d/2) :
    s = d/2-t ↔ t+s = d/2 := by omega

/-- An interior trunk segment of length one contributes no additional vertex. -/
theorem connector_empty_iff {length : ℕ} (h : 0 < length) :
    length-1 = 0 ↔ length = 1 := by omega

/-- In the monotone odd-arm example the next index remains in the next range. -/
theorem monotone_sideArm_step {h h' t : ℕ} (ht : t ≤ h) (hh : h ≤ h') :
    h-t ≤ h ∧ h-t ≤ h' := by omega

end ExactPath
