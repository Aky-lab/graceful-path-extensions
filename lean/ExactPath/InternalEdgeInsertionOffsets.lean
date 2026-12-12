import ExactPath.EvenTailOffsets
import ExactPath.EdgeExchange

namespace ExactPath.InternalEdgeInsertion
universe u
variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

abbrev DoubleVertex (V : Type u) (p : ℕ) := (V ⊕ Fin (2*p)) ⊕ Fin (2*p)

def doubleTail (G : SimpleGraph V) (x y : V) (p : ℕ) : SimpleGraph (DoubleVertex V p) :=
  pendantGraph (pendantGraph G x (2*p)) (.inl y) (2*p)

def oldVertex (p : ℕ) (v : V) : DoubleVertex V p := .inl (.inl v)
def firstTip (p : ℕ) (hp : 0<2*p) : DoubleVertex V p := .inl (pendantTip (2*p) hp)
def secondTip (p : ℕ) (hp : 0<2*p) : DoubleVertex V p := pendantTip (2*p) hp

 theorem dist_outward (f : AlphaLabeling G n) (x y : V)
    (hx : f.low x) (hy : ¬f.low y) :
    Nat.dist (f.label x).val (f.label y).val=n-f.outward x-f.outward y := by
  have hv := (f.label y).isLt
  dsimp only [AlphaLabeling.low] at hx hy
  simp only [AlphaLabeling.outward,if_pos hx,if_neg hy,Nat.dist]
  omega

/-- The two even arms, with inversion between them, have exactly the source's
old-vertex offset law and equal old-edge/tip-edge length. -/
theorem double_tail_offsets (f : AlphaLabeling G n) (x y : V) (p : ℕ)
    (hx : f.low x) (hy : ¬f.low y)
    (hpx : f.outward x<p) (hpy : f.inward y<p) :
    ∃ hp : 0<2*p, ∃ F : AlphaLabeling (doubleTail G x y p) (n+2*p+2*p),
      (∀ v,(F.low (oldVertex p v) ↔ f.low v) ∧
        F.outward (oldVertex p v)=f.inward v+p ∧
        F.inward (oldVertex p v)=f.outward v+p) ∧
      F.low (firstTip p hp) ∧ ¬F.low (secondTip p hp) ∧
      F.outward (firstTip p hp)=f.inward x+2*p ∧
      F.outward (secondTip p hp)=f.inward y := by
  obtain ⟨hp,A,hcut,hA,hAlow,hAout,hAsize⟩ := exists_even_tail_offsets f x p hpx
  have hB : A.invertBands.outward (.inl y)<p := by
    rw [AlphaLabeling.invertBands_outward,(hA y).2.2.1]
    exact hpy
  obtain ⟨_,F,hFcut,hF,hFlow,hFout,hFsize⟩ :=
    exists_even_tail_offsets A.invertBands (.inl y) p hB
  refine ⟨hp,F,?_,?_,?_,?_,?_⟩
  all_goals dsimp only [oldVertex,firstTip,secondTip]
  · intro v
    refine ⟨?_,?_,?_⟩
    · exact (hF (.inl v)).1.trans ((AlphaLabeling.invertBands_low A _).trans (hA v).1)
    · exact (hF (.inl v)).2.1.trans (congrArg (fun z => z+p)
        ((AlphaLabeling.invertBands_outward A _).trans (hA v).2.2.1))
    · exact (hF (.inl v)).2.2.1.trans
        ((AlphaLabeling.invertBands_inward A _).trans (hA v).2.1)
  · exact (hF (pendantTip (2*p) hp)).1.mpr
      ((AlphaLabeling.invertBands_low A _).mpr (hAlow.mpr hx))
  · intro h
    exact hy ((hA y).1.mp ((AlphaLabeling.invertBands_low A _).mp (hFlow.mp h)))
  · have ho := (hF (pendantTip (2*p) hp)).2.1
    rw [AlphaLabeling.invertBands_outward] at ho
    have ha := A.outward_add_inward (pendantTip (2*p) hp)
    have hx' := f.outward_add_inward x
    rw [hAout,hAsize] at ha
    exact ho.trans (by omega)
  · exact hFout.trans ((AlphaLabeling.invertBands_outward A _).trans (hA y).2.2.1)

/-- Remove the old edge and join the two far tips; exactly four p new
vertices remain, all on the path replacing that edge. -/
def exchangedGraph (G : SimpleGraph V) (x y : V) (p : ℕ) (hp : 0<2*p) :
    SimpleGraph (DoubleVertex V p) :=
  exchangeEdge (doubleTail G x y p) s(oldVertex p x,oldVertex p y)
    (firstTip p hp) (secondTip p hp)

/-- The equal-length exchange is actual alpha-labeling preservation, with the
exact outward/inward offset formulas for every retained old vertex. -/
theorem exists_exchanged_alpha (f : AlphaLabeling G n) (x y : V) (hxy : G.Adj x y)
    (p : ℕ) (hx : f.low x) (hpx : f.outward x<p) (hpy : f.inward y<p) :
    ∃ hp : 0<2*p, ∃ F : AlphaLabeling (exchangedGraph G x y p hp) (n+2*p+2*p),
      ∀ v,(F.low (oldVertex p v) ↔ f.low v) ∧
        F.outward (oldVertex p v)=f.inward v+p ∧
        F.inward (oldVertex p v)=f.outward v+p := by
  have hy : ¬f.low y := by
    intro hy
    rcases f.cross hxy with h | h <;> exact (by dsimp [AlphaLabeling.low] at hx hy; omega)
  obtain ⟨hp,F,hOld,hLow,hHigh,hOut₁,hOut₂⟩ := double_tail_offsets f x y p hx hy hpx hpy
  let old : (doubleTail G x y p).edgeSet := ⟨s(oldVertex p x,oldVertex p y),hxy⟩
  have hne : firstTip (V:=V) p hp≠secondTip p hp := by
    simp [firstTip,secondTip,pendantTip]
  have hnew : ¬(doubleTail G x y p).Adj (firstTip p hp) (secondTip p hp) := by
    simp [doubleTail,firstTip,secondTip,pendantTip,pendantGraph]
  have heq : edgeLength (fun v => (F.label v).val) s(firstTip p hp,secondTip p hp)=
      edgeLength (fun v => (F.label v).val) old.val := by
    change Nat.dist (F.label (firstTip p hp)).val (F.label (secondTip p hp)).val=
      Nat.dist (F.label (oldVertex p x)).val (F.label (oldVertex p y)).val
    rw [dist_outward F _ _ hLow hHigh,
      dist_outward F _ _ ((hOld x).1.mpr hx) (fun h => hy ((hOld y).1.mp h)),
      hOut₁,hOut₂,(hOld x).2.1,(hOld y).2.1]
    omega
  have hcross : ((F.label (firstTip p hp)).val<F.cut ∧ F.cut≤(F.label (secondTip p hp)).val) ∨
      ((F.label (secondTip p hp)).val<F.cut ∧ F.cut≤(F.label (firstTip p hp)).val) :=
    Or.inl ⟨hLow,Nat.le_of_not_gt hHigh⟩
  exact ⟨hp,F.exchange old _ _ hne hnew heq hcross,hOld⟩

end ExactPath.InternalEdgeInsertion
