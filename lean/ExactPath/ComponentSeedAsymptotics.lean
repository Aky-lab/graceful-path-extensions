import ExactPath.ComponentSeedOrder

namespace ExactPath.ComponentSubdivision
open ComponentQuotient
open scoped BigOperators
open Filter Asymptotics Topology
universe u
variable {V : Type u} (G : SimpleGraph V)

/-- Major edges are the actual original edges with positive limiting ratio. -/
def majorEdges (v : G.edgeSet → ℝ) : Set (Sym2 V) :=
  {s | ∃ e : G.edgeSet,e.val=s ∧ 0<v e}

@[simp] theorem mem_majorEdges (v : G.edgeSet → ℝ) (e : G.edgeSet) :
    e.val ∈ majorEdges G v ↔ 0<v e := by
  constructor
  · rintro ⟨f,hf,hv⟩
    have he : f=e := Subtype.ext hf
    simpa only [he] using hv
  · exact fun h => ⟨e,rfl,h⟩

 theorem majorEdges_subset (v : G.edgeSet → ℝ) : majorEdges G v ⊆ G.edgeSet := by
  rintro s ⟨e,rfl,_⟩
  exact e.property

 theorem not_mem_majorEdges (v : G.edgeSet → ℝ) (hv : ∀ e,0≤v e) (e : G.edgeSet) :
    e.val ∉ majorEdges G v ↔ v e=0 := by
  rw [mem_majorEdges,not_lt]
  exact ⟨fun h => le_antisymm h (hv e),fun h => h.le⟩

variable [Fintype V] [Fintype G.edgeSet]

/-- Exact real common order bound: original core order plus all zero-limit
edge interiors, with each actual interior counted once. -/
theorem minor_order_real (v : G.edgeSet → ℝ) (hv : ∀ e,0≤v e)
    (x : G.edgeSet → ℕ) :
    (Nat.card (MinorVertex G (majorEdges G v) x):ℝ)=
      (Nat.card V:ℝ)+∑ e ∈ Finset.univ.filter (fun e => v e=0),(x e:ℝ) := by
  classical
  rw [minor_order_eq]
  push_cast
  congr 1
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  simp only [not_mem_majorEdges G v hv]

/-- All actual minor component orders are uniformly sublinear in the same
major scale. This is derived from the source graph and ratio limits. -/
theorem minor_order_isLittleO (x : ℕ → G.edgeSet → ℕ) (v : G.edgeSet → ℝ)
    (hv : ∀ e,0≤v e)
    (ht : Tendsto (fun t => ∑ e,x t e) atTop atTop)
    (hl : ∀ e,Tendsto (fun t => SubdivisionSubsequence.ratio (x t) e)
      atTop (𝓝 (v e))) :
    (fun t => (Nat.card (MinorVertex G (majorEdges G v) (x t)):ℝ)) =o[atTop]
      (fun t => ((∑ e,x t e:ℕ):ℝ)) := by
  classical
  have hn : ∀ᶠ t in atTop,(((∑ e,x t e:ℕ):ℝ))≠0 := by
    filter_upwards [ht.eventually (eventually_ge_atTop 1)] with t h
    exact_mod_cast (show (∑ e,x t e)≠0 by omega)
  apply (isLittleO_iff_tendsto' (hn.mono (fun _ h hz => (h hz).elim))).mpr
  have hm := SubdivisionSubsequence.minor_sum_ratio_tendsto_zero hl
  have hc := (tendsto_const_div_atTop_nhds_zero_nat (Nat.card V:ℝ)).comp ht
  have hh := hc.add hm
  simp only [Function.comp_apply,add_zero] at hh
  convert hh using 1
  funext t
  rw [minor_order_real G v hv (x t),add_div]

/-- The shared sublinear bound dominates every actual component seed. -/
theorem each_seed_order_le (v : G.edgeSet → ℝ) (hG : G.IsAcyclic)
    (x : G.edgeSet → ℕ) (c : Component G (majorEdges G v)) :
    (Nat.card (SeedVertex G (majorEdges G v) x c):ℝ) ≤
      (Nat.card (MinorVertex G (majorEdges G v) x):ℝ) := by
  exact_mod_cast seed_order_le G (majorEdges G v) hG x c

/-- Fixed seed stubs preserve the same uniform sublinear order bound. -/
theorem minor_order_add_constant_isLittleO (x : ℕ → G.edgeSet → ℕ) (v : G.edgeSet → ℝ)
    (hv : ∀ e,0≤v e)
    (ht : Tendsto (fun t => ∑ e,x t e) atTop atTop)
    (hl : ∀ e,Tendsto (fun t => SubdivisionSubsequence.ratio (x t) e)
      atTop (𝓝 (v e))) (B : ℕ) :
    (fun t => ((Nat.card (MinorVertex G (majorEdges G v) (x t))+B:ℕ):ℝ)) =o[atTop]
      (fun t => ((∑ e,x t e:ℕ):ℝ)) := by
  have hm := minor_order_isLittleO G x v hv ht hl
  have hn : ∀ᶠ t in atTop,(((∑ e,x t e:ℕ):ℝ))≠0 := by
    filter_upwards [ht.eventually (eventually_ge_atTop 1)] with t h
    exact_mod_cast (show (∑ e,x t e)≠0 by omega)
  have hc : (fun _ : ℕ => (B:ℝ)) =o[atTop] (fun t => ((∑ e,x t e:ℕ):ℝ)) := by
    apply (isLittleO_iff_tendsto' (hn.mono (fun _ h hz => (h hz).elim))).mpr
    exact (tendsto_const_div_atTop_nhds_zero_nat (B:ℝ)).comp ht
  simpa only [Nat.cast_add] using hm.add hc

/-- The bound includes actual appended stub vertices, not merely their labels. -/
theorem stubbed_seed_order_le (v : G.edgeSet → ℝ) (hG : G.IsAcyclic)
    (x : G.edgeSet → ℕ) (c : Component G (majorEdges G v))
    (q B : ℕ) (hq : q≤B) :
    Nat.card ((SeedVertex G (majorEdges G v) x c) ⊕ Fin q) ≤
      Nat.card (MinorVertex G (majorEdges G v) x)+B := by
  rw [Nat.card_sum,Nat.card_fin]
  exact Nat.add_le_add (seed_order_le G (majorEdges G v) hG x c) hq

end ExactPath.ComponentSubdivision
