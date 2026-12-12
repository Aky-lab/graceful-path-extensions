import ExactPath.TipGapExtremePorts
import ExactPath.ClassIndexChainPaths

/-! Positive half of R4, built by actual graph joins. A unit third leg permits
both extreme marked ports, for arbitrary lengths of the two marked legs. -/
namespace ExactPath.TipGap

noncomputable def singletonIndexing : AlphaIndexing (SimpleGraph.pathGraph 1) 1 0 where
  nonempty := by decide
  vertex := Equiv.ofBijective (fun _ : Fin 1 => (Sum.inl 0 : Fin 1 ⊕ Fin 0)) (by decide)
  colors := (pathEdgeEquiv 1)
  cross := by
    intro x y h
    fin_cases x
    fin_cases y
    exact False.elim (h.ne rfl)
  edge_sum e := Fin.elim0 ((pathEdgeEquiv 1) e)

variable {V : Type*} {G : SimpleGraph V} {a b : ℕ}

/-- Add a single leaf at a last-index hub, in the opposite class. The hub
remains last and any first-index mark remains first. -/
theorem attach_unit_preserves_ports (f : AlphaIndexing G a b) (hub first : V)
    (hh : classDeficit (f.vertex hub) = 0) (hf : classIndex (f.vertex first) = 0) :
    ∃ A B, ∃ F : AlphaIndexing (bridgeGraph G (SimpleGraph.pathGraph 1) hub 0) A B,
      classIndex (F.vertex (.inl first)) = 0 ∧
      classDeficit (F.vertex (.inl hub)) = 0 := by
  cases h : f.vertex hub with
  | inl i =>
    let g := singletonIndexing.swapClasses
    have hop : (f.vertex hub).isLeft ≠ (g.vertex 0).isLeft := by
      simp [g,singletonIndexing,AlphaIndexing.swapClasses,h]
    have hm : classDeficit (f.vertex hub) = classIndex (g.vertex 0) := by
      simpa [g,singletonIndexing,AlphaIndexing.swapClasses,classIndex] using hh
    refine ⟨a+0,b+1,f.append g hub 0 hop hm,?_,?_⟩
    · change classIndex (chainVertex f g (.inl first)) = 0
      rw [chainVertex_left_index]
      exact hf
    · change classDeficit (chainVertex f g (.inl hub)) = 0
      simpa [chainVertex,h,classDeficit] using hh
  | inr i =>
    let g := singletonIndexing
    have hop : (f.vertex hub).isLeft ≠ (g.vertex 0).isLeft := by
      simp [g,singletonIndexing,h]
    have hm : classDeficit (f.vertex hub) = classIndex (g.vertex 0) := by
      simpa [g,singletonIndexing,classIndex] using hh
    refine ⟨a+1,b+0,f.append g hub 0 hop hm,?_,?_⟩
    · change classIndex (chainVertex f g (.inl first)) = 0
      rw [chainVertex_left_index]
      exact hf
    · change classDeficit (chainVertex f g (.inl hub)) = 0
      simpa [chainVertex,h,classDeficit] using hh

theorem zero_endpoint_allowed {n : ℕ} (hn : 0 < n) : AllowedPathEndpoint n 0 := by
  unfold AllowedPathEndpoint
  constructor
  · omega
  · omega

/-- Extend a last-index hub by any positive path, retaining an existing first
mark and making the new far tip last. -/
theorem attach_path_extreme_ports (f : AlphaIndexing G a b) (hub first : V)
    (hh : classDeficit (f.vertex hub) = 0) (hf : classIndex (f.vertex first) = 0)
    (n : ℕ) (hn : 0 < n) :
    ∃ A B, ∃ F : AlphaIndexing
      (bridgeGraph G (SimpleGraph.pathGraph n) hub (pathFirst hn)) A B,
      classIndex (F.vertex (.inl first)) = 0 ∧
      classDeficit (F.vertex (.inr (pathLast hn))) = 0 := by
  obtain ⟨g,hin,_,hout⟩ := exists_path_ports n 0 (zero_endpoint_allowed hn)
  by_cases hop : (f.vertex hub).isLeft ≠ (g.vertex (pathFirst hn)).isLeft
  · have hm : classDeficit (f.vertex hub) = classIndex (g.vertex (pathFirst hn)) :=
      hh.trans hin.symm
    refine ⟨a+(n+1)/2,b+n/2,f.append g hub (pathFirst hn) hop hm,?_,?_⟩
    · change classIndex (chainVertex f g (.inl first)) = 0
      rw [chainVertex_left_index]
      exact hf
    · simpa using hout
  · have hop' : (f.vertex hub).isLeft ≠ (g.swapClasses.vertex (pathFirst hn)).isLeft := by
      rw [swapClasses_color]
      simp only [ne_eq, not_not] at hop
      rw [hop]
      cases hc : (g.vertex (pathFirst hn)).isLeft <;> simp
    have hm : classDeficit (f.vertex hub) = classIndex (g.swapClasses.vertex (pathFirst hn)) := by
      simpa using hh.trans hin.symm
    refine ⟨a+n/2,b+(n+1)/2,f.append g.swapClasses hub (pathFirst hn) hop' hm,?_,?_⟩
    · change classIndex (chainVertex f g.swapClasses (.inl first)) = 0
      rw [chainVertex_left_index]
      exact hf
    · simpa using hout

def unitThirdGraph (L M : ℕ) (hM : 0 < M) :=
  bridgeGraph
    (bridgeGraph (SimpleGraph.pathGraph (L+1)) (SimpleGraph.pathGraph 1) (Fin.last L) 0)
    (SimpleGraph.pathGraph M) (.inl (Fin.last L)) (pathFirst hM)

/-- Literal spider with marked arms of lengths L and M and a unit third arm.
The first mark is the beginning of the L-arm and the last is the far M-tip. -/
theorem unit_third_extreme_labeling (L M : ℕ) (hM : 0 < M) :
    ∃ A B, ∃ F : AlphaIndexing (unitThirdGraph L M hM) A B,
      classIndex (F.vertex (.inl (.inl 0))) = 0 ∧
      classDeficit (F.vertex (.inr (pathLast hM))) = 0 := by
  obtain ⟨f,hfirst,_,hlast⟩ := exists_path_ports (L+1) 0 (zero_endpoint_allowed (by omega))
  obtain ⟨a,b,g,hgfirst,hghub⟩ := attach_unit_preserves_ports f (Fin.last L) 0
    (by simpa [pathLast] using hlast) (by simpa [pathFirst] using hfirst)
  exact attach_path_extreme_ports g (.inl (Fin.last L)) (.inl 0) hghub hgfirst M hM

end ExactPath.TipGap
