import ExactPath.ValleyPatternAdmissibility
import ExactPath.FourLeafPatternExtraction

namespace ExactPath.ValleyPattern
open ComponentSubdivision ComponentQuotient ComponentAbsorption Filter Topology
variable {V : Type} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (S : Set G.edgeSet) (hG : G.IsTree) (P : HostPattern G S)

/-- A genuine exceptional sequence before the bounded-coordinate branch is
removed. Its fixed/divergent alternative is simultaneous at every actual site. -/
structure SplitBad where
  counts : ℕ → G.edgeSet → ℕ
  limit : G.edgeSet → ℝ
  injective : Function.Injective counts
  bad : ∀i,counts i∈alphaExceptions G (canonicalOrientation G) S
  admissible : ∀i,CountsAdmissible G S hG P (counts i)
  split : ∀e,(∀i,counts i e=counts 0 e) ∨ Tendsto (fun i=>counts i e) atTop atTop
  some_diverges : ∃e,Tendsto (fun i=>counts i e) atTop atTop
  total_diverges : Tendsto (fun i=>∑e,counts i e) atTop atTop
  limit_nonneg : ∀e,0≤limit e
  limit_le_one : ∀e,limit e≤1
  limit_sum : ∑e,limit e=1
  positive_limit : ∃e,0<limit e
  converges : ∀e,Tendsto (fun i=>SubdivisionSubsequence.ratio (counts i) e) atTop (𝓝 (limit e))

 theorem exists_splitBad (hinfinite : (valleyExceptions G S hG P).Infinite) :
    Nonempty (SplitBad G S hG P) := by
  obtain ⟨x,v,hx,hbad,_,hs,hd,ht,hr,hv,hpos,hl⟩ :=
    SubdivisionSubsequence.infinite_set_normalized_extraction
      (valleyExceptions G S hG P) hinfinite (fun _=>())
  exact ⟨⟨x,v,hx,fun i=>(hbad i).1,fun i=>(hbad i).2,hs,hd,ht,
    fun e=>(hr e).1,fun e=>(hr e).2,hv,hpos,hl⟩⟩

namespace SplitBad
variable {G S hG P} (D : SplitBad G S hG P)

def survivors : Set G.edgeSet :=
  {e | e∈S ∧ Tendsto (fun i=>D.counts i e) atTop atTop}

def fixedSites : Set G.edgeSet := S \ D.survivors

 theorem divergent_not_fixed {e : G.edgeSet}
    (hd : Tendsto (fun i=>D.counts i e) atTop atTop) :
    ¬∀i,D.counts i e=D.counts 0 e := by
  intro hf
  obtain ⟨i,hi⟩ := (hd.eventually (eventually_ge_atTop (D.counts 0 e+1))).exists
  rw [hf i] at hi
  omega

 theorem divergent_mem_sites {e : G.edgeSet}
    (hd : Tendsto (fun i=>D.counts i e) atTop atTop) : e∈S := by
  by_contra he
  apply D.divergent_not_fixed hd
  intro i
  rw [(D.bad i).1 e he,(D.bad 0).1 e he]

 theorem survivors_nonempty : D.survivors.Nonempty := by
  obtain ⟨e,he⟩ := D.some_diverges
  exact ⟨e,D.divergent_mem_sites he,he⟩

 theorem survivors_subset : D.survivors⊆S := fun _ h=>h.1
 theorem fixedSites_subset : D.fixedSites⊆S := fun _ h=>h.1

 theorem fixed_on_fixedSites (e : G.edgeSet) (he : e∈D.fixedSites) :
    ∀i,D.counts i e=D.counts 0 e := by
  rcases D.split e with hf|hd
  · exact hf
  · exact (he.2 ⟨he.1,hd⟩).elim

 theorem remaining_eq_survivors : S \ D.fixedSites=D.survivors := by
  ext e
  simp only [fixedSites,Set.mem_diff]
  have hs := D.survivors_subset
  tauto

 theorem fixedSites_empty_iff : D.fixedSites=∅ ↔
    ∀e∈S,Tendsto (fun i=>D.counts i e) atTop atTop := by
  constructor
  · intro hf e he
    have hm : e∉D.fixedSites := by rw [hf]; exact Set.notMem_empty _
    have hs : e∈D.survivors := by
      by_contra hh
      exact hm ⟨he,hh⟩
    exact hs.2
  · intro hd
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro e he
    exact he.2 ⟨he.1,hd e he.1⟩

/-- Once actual absorbed smaller hosts eliminate the fixed block, this is
exactly the normalized graph counterexample structure used by lifting. -/
def normalized (hfixed : D.fixedSites=∅) : FourLeafPattern.NormalizedBad G S :=
  ⟨D.counts,D.limit,D.injective,D.bad,(D.fixedSites_empty_iff.mp hfixed),D.total_diverges,
    D.limit_nonneg,D.limit_le_one,D.limit_sum,D.positive_limit,D.converges⟩

 theorem normalized_admissible (hfixed : D.fixedSites=∅) (i : ℕ) :
    CountsAdmissible G S hG P ((D.normalized hfixed).counts i) := D.admissible i

end SplitBad
end ExactPath.ValleyPattern
