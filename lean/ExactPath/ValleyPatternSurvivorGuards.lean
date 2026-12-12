import ExactPath.ValleyPatternSequence
import ExactPath.ValleyPatternQuotientClass

/-! # Guard closure is forced by the actual divergent survivor sequence -/
namespace ExactPath.ValleyPattern
open ComponentQuotient ComponentAbsorption Filter
variable {V : Type} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (S : Set G.edgeSet) (hG : G.IsTree) (P : HostPattern G S)
  (D : SplitBad G S hG P)
attribute [local instance] Classical.propDecidable

 theorem SplitBad.survivor_guards
    (v : P.toSpine.Off)
    (hv : s(v.val,P.toSpine.attachment (quotient G (originalCut G S)) v) ∈
      coarseEdges G (originalCut G D.survivors) (originalCut G S))
    (y : Component G (originalCut G S))
    (hy : (quotient G (originalCut G S)).Adj
      (P.toSpine.attachment (quotient G (originalCut G S)) v) y) :
    s(P.toSpine.attachment (quotient G (originalCut G S)) v,y) ∈
      coarseEdges G (originalCut G D.survivors) (originalCut G S) := by
  obtain ⟨a,⟨e,he,hea⟩,hamap⟩ := hv
  subst a
  obtain ⟨x,z,hxz,hsel,hx,hz⟩ :=
    (quotient_adj_iff_exists_original G (originalCut G S) hG.isAcyclic
      (originalCut_subset G S) _ _).mp hy
  let f : G.edgeSet := ⟨s(x,z),hxz⟩
  have hcount : ∀ i,D.counts i e ≤ D.counts i f := by
    intro i
    have hg := (D.admissible i).1 v y hy
    have hleft : patternWeight G S hG (D.counts i)
        s(v.val,P.toSpine.attachment (quotient G (originalCut G S)) v) =
          ((D.counts i e+1:ℕ):ℝ) := by
      rw [← hamap]
      obtain ⟨a,ha⟩ := e
      induction a using Sym2.inductionOn with
      | _ a b =>
        rw [Sym2.map_mk,patternWeight_original G S hG _ (by exact ⟨⟨s(a,b),ha⟩,he.1,rfl⟩)]
        exact physicalWeight_edge G _ ⟨s(a,b),ha⟩
    have hright : patternWeight G S hG (D.counts i)
        s(P.toSpine.attachment (quotient G (originalCut G S)) v,y) =
          ((D.counts i f+1:ℕ):ℝ) := by
      rw [← hx,← hz,patternWeight_original G S hG _ hsel]
      exact physicalWeight_edge G _ f
    rw [hleft,hright] at hg
    exact Nat.succ_le_succ_iff.mp (by exact_mod_cast hg)
  have hd := tendsto_atTop_mono hcount he.2
  refine ⟨s(x,z),⟨f,⟨D.divergent_mem_sites hd,hd⟩,rfl⟩,?_⟩
  simp only [Sym2.map_mk,hx,hz]

 theorem SplitBad.survivor_cut_nonempty :
    (coarseEdges G (originalCut G D.survivors) (originalCut G S)).Nonempty := by
  obtain ⟨e,he⟩ := D.survivors_nonempty
  exact ⟨e.val.map (componentOf G (originalCut G S)),e.val,⟨e,he,rfl⟩,rfl⟩

noncomputable def SplitBad.survivorPattern : HostPattern G D.survivors := by
  classical
  letI : Fintype (Component G (originalCut G S)) := Fintype.ofFinite _
  letI : Fintype (Component G (originalCut G D.survivors)) := Fintype.ofFinite _
  letI : Fintype (Component (quotient G (originalCut G S))
    (coarseEdges G (originalCut G D.survivors) (originalCut G S))) := Fintype.ofFinite _
  exact P.refine G (originalCut G D.survivors) (originalCut G S)
    (Set.image_mono D.survivors_subset) (originalCut_subset G S) hG
    (D.survivor_cut_nonempty G S hG P) (D.survivor_guards G S hG P)

 theorem SplitBad.survivorPattern_admissible (i : ℕ) :
    CountsAdmissible G D.survivors hG (D.survivorPattern G S hG P) (D.counts i) := by
  classical
  letI : Fintype (Component G (originalCut G S)) := Fintype.ofFinite _
  letI : Fintype (Component G (originalCut G D.survivors)) := Fintype.ofFinite _
  letI : Fintype (Component (quotient G (originalCut G S))
    (coarseEdges G (originalCut G D.survivors) (originalCut G S))) := Fintype.ofFinite _
  exact P.refine_admissible G (originalCut G D.survivors) (originalCut G S)
    (Set.image_mono D.survivors_subset) (originalCut_subset G S) hG
    (D.survivor_cut_nonempty G S hG P) (D.survivor_guards G S hG P)
    (physicalWeight G (D.counts i)) (D.admissible i)

end ExactPath.ValleyPattern
