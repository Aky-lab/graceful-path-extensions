import ExactPath.TailParity

namespace ExactPath
universe u
variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

/-- Every sufficiently long path has the prescribed first high-band offset,
with no parity restriction on its order. -/
theorem exists_high_offset_path (k y : ℕ) (hk : 4*y+3≤k) :
    ∃ hkpos : 0<k, ∃ g : AlphaLabeling (SimpleGraph.pathGraph k) (k-1),
      (g.label (pathFirst hkpos)).val=g.cut+y := by
  by_cases heven : k%2=0
  · have he : k=2*(k/2) := by omega
    obtain ⟨g,hc,hf,_⟩ := exists_even_high_path (k/2) y (by omega)
    have result : ∃ hkpos : 0<2*(k/2), ∃ g :
        AlphaLabeling (SimpleGraph.pathGraph (2*(k/2))) (2*(k/2)-1),
        (g.label (pathFirst hkpos)).val=g.cut+y := ⟨by omega,g,by omega⟩
    rw [←he] at result
    exact result
  · have he : k=2*(k/2)+1 := by omega
    obtain ⟨g,hc,hf,_⟩ := exists_odd_high_path (k/2) y (by omega)
    have result : ∃ hkpos : 0<2*(k/2)+1, ∃ g :
        AlphaLabeling (SimpleGraph.pathGraph (2*(k/2)+1)) (2*(k/2)+1-1),
        (g.label (pathFirst hkpos)).val=g.cut+y := ⟨by omega,g,by omega⟩
    rw [←he] at result
    exact result

/-- A supplied alpha graph admits every sufficiently long literal pendant path.
The length bound is explicit and covers both parities. -/
theorem exists_alpha_pendant_of_large (f : AlphaLabeling G n) (r : V)
    (k : ℕ) (hk : 4*n+3≤k) :
    Nonempty (AlphaLabeling (pendantGraph G r k) (n+k)) := by
  have lowCase : ∀ f : AlphaLabeling G n, (f.label r).val<f.cut →
      Nonempty (AlphaLabeling (pendantGraph G r k) (n+k)) := by
    intro f hr
    obtain ⟨hkpos,g,hmark⟩ := exists_high_offset_path k (f.label r).val
      (by have := (f.label r).isLt; omega)
    have hsize : n+(k-1)+1=n+k := by omega
    have hgraph := pendantGraph_eq_bridge G r k hkpos
    have result : Nonempty (AlphaLabeling
        (bridgeGraph G (SimpleGraph.pathGraph k) r (pathFirst hkpos)) (n+(k-1)+1)) :=
      ⟨f.blockJoin g r (pathFirst hkpos) hmark hr⟩
    rw [hsize,←hgraph] at result
    exact result
  by_cases hr : (f.label r).val<f.cut
  · exact lowCase f hr
  · apply lowCase f.complement
    change (Fin.revPerm (f.label r)).val<n+1-f.cut
    rw [rev_value]
    have := (f.label r).isLt
    omega

/-- A single actual pendant-tail alpha seed implies all sufficiently large
lengths at the same root of the same original graph. -/
theorem alpha_pendant_eventually_of_seed (G : SimpleGraph V) (r : V)
    (l : ℕ) (hl : 0<l) (f : AlphaLabeling (pendantGraph G r l) n) :
    ∃ L, ∀ k, L≤k → Alpha (pendantGraph G r k) := by
  refine ⟨l+4*n+3, ?_⟩
  intro k hk
  obtain ⟨F⟩ := exists_alpha_pendant_of_large f (pendantTip l hl) (k-l) (by omega)
  let i := pendantConcatIso G r l (k-l) hl
  have result : Alpha (pendantGraph G r (l+(k-l))) :=
    ⟨n+(k-l), ⟨F.pullback i.symm⟩⟩
  rw [show l+(k-l)=k by omega] at result
  exact result

end ExactPath
