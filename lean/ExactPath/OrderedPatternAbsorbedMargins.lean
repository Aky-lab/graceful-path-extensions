import ExactPath.OrderedAsymptoticHostLimits

/-! # Actual positive-length margins after bounded-coordinate absorption -/
namespace ExactPath.OrderedPattern
open ComponentQuotient ComponentAbsorption ComponentSubdivision
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (O : Orientation G) (b : G.edgeSet → ℕ) (hG : G.IsTree) (M : Set G.edgeSet)
  (hb : ∀e ∈ M,b e=0)

/-- Every remaining quotient edge reads its original count, even after the
fixed host gains interior vertices. -/
theorem absorbed_patternValue (n : G.edgeSet → ℕ) :
    (fun e => patternValue G hG (originalCut G M) (originalCut_subset G M)
      (fun e => ((n e+1:ℕ):ℝ)) ((collapseQuotientIso G O b hG M hb).mapEdgeSet e)) =
    patternValue (Host G O b) (ComponentSubdivision.isTree G O b hG)
      (liftedCut G O b hG M) (liftedCut_subset G O b hG M)
      (fun f => ((freshCount G O b n hG f+1:ℕ):ℝ)) := by
  funext e
  obtain ⟨a,rfl⟩ := (selectedEdgeEquiv (Host G O b) (liftedCut G O b hG M)
    (ComponentSubdivision.isTree G O b hG).isAcyclic (liftedCut_subset G O b hG M)).surjective e
  obtain ⟨f,rfl⟩ := (liftedCutEquiv G O b hG M hb).surjective a
  rw [collapseQuotientIso_edge]
  simp only [patternValue,Data.retainedEdge,Equiv.symm_apply_apply]
  rw [freshCount,liftedCutEquiv_origin]
  rfl

variable (S : Set G.edgeSet) (hMS : M ⊆ S)
  [Fintype (quotient G (originalCut G S)).edgeSet]
  (D : Data (quotient G (originalCut G S)))

/-- Bounds on all original selected lengths imply the inherited bounds on the
literal absorbed host. Removed bounded sites contribute no negative terms. -/
theorem boundedAbsorption_relativeMargin
    [Fintype (quotient (Host G O b) (liftedCut G O b hG M)).edgeSet]
    (eta : ℝ) (heta : 0≤1+eta) (m n : G.edgeSet → ℕ)
    (hn : ∀e∈M,n e=m e)
    (hm : D.RelativeMargin eta (patternValue G hG (originalCut G S) (originalCut_subset G S)
      (fun e => ((m e+1:ℕ):ℝ)))) :
    (boundedAbsorptionData G O b hG S M hMS hb D).RelativeMargin eta
      (patternValue (Host G O b) (ComponentSubdivision.isTree G O b hG)
        (liftedCut G O b hG M) (liftedCut_subset G O b hG M)
        (fun f => ((freshCount G O b n hG f+1:ℕ):ℝ))) := by
  classical
  letI : Fintype (quotient G (originalCut G M)).edgeSet := Fintype.ofFinite _
  letI : Fintype (quotient (quotient G (originalCut G S))
    (coarseEdges G (originalCut G M) (originalCut G S))).edgeSet := Fintype.ofFinite _
  have hc := Data.coarsen_relativeMargin G (originalCut G M) (originalCut G S)
    (Set.image_mono hMS) hG (originalCut_subset G S) D eta heta
    (patternValue G hG (originalCut G S) (originalCut_subset G S) (fun e => ((m e+1:ℕ):ℝ)))
    (fun e => Nat.cast_nonneg _) hm
  rw [coarsened_patternValue] at hc
  have heq : patternValue G hG (originalCut G M) (originalCut_subset G M)
      (fun e => ((m e+1:ℕ):ℝ)) =
      patternValue G hG (originalCut G M) (originalCut_subset G M)
      (fun e => ((n e+1:ℕ):ℝ)) := by
    funext e
    let a := Data.retainedEdge (originalCut G M) hG.isAcyclic (originalCut_subset G M) e
    have ha : a ∈ M := (originalCut_mem G M a).mp
      ((selectedEdgeEquiv G (originalCut G M) hG.isAcyclic (originalCut_subset G M)).symm e).property
    exact congrArg (fun t : ℕ => ((t+1:ℕ):ℝ)) (hn a ha).symm
  rw [heq] at hc
  have ht := (D.coarsen G (originalCut G M) (originalCut G S) (Set.image_mono hMS)
    hG (originalCut_subset G S)).pullback_relativeMargin
      (collapseQuotientIso G O b hG M hb) eta _ hc
  rw [absorbed_patternValue] at ht
  exact ht

end ExactPath.OrderedPattern
