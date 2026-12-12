import ExactPath.FourLeafPatternMajorTree
import ExactPath.ComponentAbsorptionCounts
import ExactPath.RootedTailTheorem

/-! # Actual varying and fixed seeds on a common final tail -/
namespace ExactPath.FourLeafPattern
open ComponentSubdivision ComponentQuotient ComponentAbsorption ComponentMinorPattern
  TreeBranchPattern Filter Asymptotics
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (S : Set G.edgeSet) (hG : G.IsTree) (D : NormalizedBad G S)

include hG in
 theorem varying_seeds_eventually_alpha (O : Orientation G)
    (hpattern : Nat.card (Leaves (quotient G (originalCut G S)))≤4)
    (ih : ∀ (W : Type u) [Finite W] (H : SimpleGraph W) (T : Set H.edgeSet),
      H.IsTree → Nat.card T<Nat.card S →
      Nat.card (Leaves (quotient H (originalCut H T)))≤4 →
      (alphaExceptions H (canonicalOrientation H) T).Finite) :
    ∀ᶠ i in atTop,∀ c : Component G D.majorCut,
      (actualSites G D.majorCut (originalCut G S) c).Nonempty →
        Alpha (seedGraph G D.majorCut O (D.counts i) c) := by
  apply eventually_all_varying_seeds_alpha G O D.majorCut (originalCut G S)
    D.majorCut_subset_sites hG (originalCut_subset G S) 4 D.majorCut_nonempty hpattern
  · intro W _ H T hH hcard hleaf
    apply ih W H T hH _ hleaf
    simpa only [originalCut_card] using hcard
  · intro i e he
    exact D.zero_off_sites i e ((originalCut_mem G S e).not.mp he)
  · intro e he
    exact D.divergent e ((originalCut_mem G S e).mp he)

 theorem fixed_seed_counts_zero (c : Component G D.majorCut)
    (hc : ¬(actualSites G D.majorCut (originalCut G S) c).Nonempty)
    (i : ℕ) (e : (componentGraph G D.majorCut c).edgeSet) :
    D.counts i (seedEdge G D.majorCut c e)=0 := by
  have hn : (seedEdge G D.majorCut c e).val ∉ originalCut G S :=
    fun he => hc ⟨e,he⟩
  exact D.zero_off_sites i _ ((originalCut_mem G S _).not.mp hn)

/-- A seed with no varying minor site is exactly its fixed original component,
up to the explicit empty-interior names in the literal subdivision API. -/
noncomputable def fixedSeedIso (O : Orientation G) (c : Component G D.majorCut)
    (hc : ¬(actualSites G D.majorCut (originalCut G S) c).Nonempty) (i : ℕ) :
    seedGraph G D.majorCut O (D.counts i) c ≃g componentGraph G D.majorCut c :=
  (countIso _ (seedOrientation G D.majorCut O c) _ (fun _ => 0)
    (funext (fixed_seed_counts_zero G S D c hc i))).trans
      ((orientationIso _ (seedOrientation G D.majorCut O c) (canonicalOrientation _) (fun _ => 0)).trans
        (unitIso (componentGraph G D.majorCut c)))

@[simp] theorem fixedSeedIso_old (O : Orientation G) (c : Component G D.majorCut)
    (hc : ¬(actualSites G D.majorCut (originalCut G S) c).Nonempty)
    (i : ℕ) (v : Fiber G D.majorCut c) : fixedSeedIso G S D O c hc i (.inl v)=v := by
  exact congrArg
    ((orientationIso _ (seedOrientation G D.majorCut O c) (canonicalOrientation _) (fun _ => 0)).trans
      (unitIso (componentGraph G D.majorCut c)))
    (countIso_original _ (seedOrientation G D.majorCut O c) _ (fun _ => 0)
      (funext (fixed_seed_counts_zero G S D c hc i)) v)

include hG in
/-- One constant stub makes a fixed component alpha at every sequence index.
The stub is chosen at the actual prescribed old port, independently of time. -/
theorem exists_fixed_seed_stub (O : Orientation G) (c : Component G D.majorCut)
    (hc : ¬(actualSites G D.majorCut (originalCut G S) c).Nonempty)
    (v : Fiber G D.majorCut c) :
    ∃ q : ℕ,0<q ∧ ∀ i,Alpha (pendantGraph (seedGraph G D.majorCut O (D.counts i) c) (.inl v) q) := by
  obtain ⟨q,hq,ha⟩ := exists_alpha_tail_seed (componentGraph G D.majorCut c) v
    (componentGraph_isTree G D.majorCut hG.isAcyclic c)
  refine ⟨q,hq,fun i => ?_⟩
  apply (alpha_iso_iff (pendantIso (fixedSeedIso G S D O c hc i) (.inl v) q)).mpr
  simpa only [fixedSeedIso_old] using ha

/-- Actual shared component order, before any fixed stubs. -/
noncomputable def seedOrderBound (i : ℕ) : ℕ := Nat.card (MinorVertex G D.majorCut (D.counts i))

 theorem seedOrderBound_sublinear :
    (fun i => (seedOrderBound G S D i:ℝ)) =o[atTop] (fun i => ((∑ e,D.counts i e:ℕ):ℝ)) :=
  minor_order_isLittleO G D.counts D.limit D.limit_nonneg D.total_diverges D.converges

 theorem stubOrderBound_sublinear (B : ℕ) :
    (fun i => ((seedOrderBound G S D i+B:ℕ):ℝ)) =o[atTop]
      (fun i => ((∑ e,D.counts i e:ℕ):ℝ)) :=
  minor_order_add_constant_isLittleO G D.counts D.limit D.limit_nonneg D.total_diverges D.converges B

end ExactPath.FourLeafPattern
