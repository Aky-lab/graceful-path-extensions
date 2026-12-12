import ExactPath.LeafTailTransport
import ExactPath.TailParity
import ExactPath.TwoPointPathBounds

/-! The unconditional leaf step for a one-pendant-path alpha seed.
Every construction uses finite label equivalences and literal graph isomorphisms. -/
namespace ExactPath
universe u
variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

/-- Flattening two pendant segments preserves the original core labels. -/
def AlphaLabeling.concatPendant (G : SimpleGraph V) (r : V)
    (l k : ℕ) (hl : 0<l)
    (F : AlphaLabeling (pendantGraph (pendantGraph G r l) (pendantTip l hl) k) n) :
    AlphaLabeling (pendantGraph G r (l+k)) n :=
  F.pullback (pendantConcatIso G r l k hl).symm

@[simp] theorem AlphaLabeling.concatPendant_cut (G : SimpleGraph V) (r : V)
    (l k : ℕ) (hl : 0<l)
    (F : AlphaLabeling (pendantGraph (pendantGraph G r l) (pendantTip l hl) k) n) :
    (F.concatPendant G r l k hl).cut=F.cut := rfl

@[simp] theorem AlphaLabeling.concatPendant_old (G : SimpleGraph V) (r : V)
    (l k : ℕ) (hl : 0<l)
    (F : AlphaLabeling (pendantGraph (pendantGraph G r l) (pendantTip l hl) k) n)
    (v : V) :
    (F.concatPendant G r l k hl).label (.inl v)=F.label (.inl (.inl v)) := rfl

@[simp] theorem AlphaLabeling.concatPendant_tip (G : SimpleGraph V) (r : V)
    (l k : ℕ) (hl : 0<l) (hk : 0<k)
    (F : AlphaLabeling (pendantGraph (pendantGraph G r l) (pendantTip l hl) k) n) :
    (F.concatPendant G r l k hl).label (pendantTip (l+k) (by omega))=
      F.label (pendantTip k hk) := by
  change F.label ((pendantConcatIso G r l k hl).symm
    (pendantTip (l+k) (by omega))) = _
  apply congrArg F.label
  have h := (pendantConcatIso G r l k hl).toEquiv.symm_apply_apply (pendantTip k hk)
  change (pendantConcatIso G r l k hl).symm
    ((pendantConcatIso G r l k hl) (pendantTip k hk)) = _ at h
  rw [pendantConcatIso_tip G r l k hl hk] at h
  exact h

/-- Extend a positive existing tail until the chosen core vertex and tip are
both on the low side. The statement concerns the same literal core and root. -/
theorem exists_low_tip_extension (G : SimpleGraph V) (r u : V)
    (l : ℕ) (hl : 0<l) (f : AlphaLabeling (pendantGraph G r l) n) :
    ∃ L, ∃ hL : 0<L, ∃ m, ∃ F : AlphaLabeling (pendantGraph G r L) m,
      (F.label (.inl u)).val<F.cut ∧
      (F.label (pendantTip L hL)).val<F.cut := by
  obtain ⟨k,hk,F,hu,htip⟩ := exists_low_tip_pendant f (.inl u) (pendantTip l hl)
  refine ⟨l+k, by omega, n+k, F.concatPendant G r l k hl, ?_, ?_⟩
  · simpa only [AlphaLabeling.concatPendant_old, AlphaLabeling.concatPendant_cut] using hu
  · simpa only [AlphaLabeling.concatPendant_tip G r l k hl hk,
      AlphaLabeling.concatPendant_cut] using htip

/-- Adding one leaf to the core preserves the existence of a positive
alpha-labeled pendant extension. No path-labeling provider is assumed. -/
theorem exists_alpha_tail_after_leaf (G : SimpleGraph V) (r u : V)
    (l : ℕ) (hl : 0<l) (f : AlphaLabeling (pendantGraph G r l) n) :
    ∃ L, 0<L ∧ Alpha (pendantGraph
      (bridgeGraph G (SimpleGraph.pathGraph 1) u 0) (.inl r) L) := by
  obtain ⟨L,hL,m,F,hu,hr⟩ := exists_low_tip_extension G r u l hl f
  let x := F.cut-1-(F.label (.inl u)).val
  let y := (F.label (pendantTip L hL)).val
  let t := 4*x+y+4
  have ht : y<t := by dsimp [t]; omega
  obtain ⟨A,hcut,hold,htip⟩ := exists_amplified_pendant F (pendantTip L hL) hr t ht
  let B := A.concatPendant G r L (2*t) hL
  let Y := F.cut+t-1-y
  let p := 2*x+Y+1
  have htp : 0<2*t := by omega
  have hL' : 0<L+2*t := by omega
  have hBu : (B.label (.inl u)).val=x := by
    change ((A.concatPendant G r L (2*t) hL).label (.inl u)).val = x
    rw [AlphaLabeling.concatPendant_old,hold (.inl u) hu]
  have hBr : (B.label (pendantTip (L+2*t) hL')).val=Y := by
    change ((A.concatPendant G r L (2*t) hL).label (pendantTip (L+2*t) hL')).val = Y
    rw [AlphaLabeling.concatPendant_tip G r L (2*t) hL htp,htip]
  have hBc : B.cut=F.cut+t := hcut
  have hxl : x<B.cut := by dsimp [x]; rw [hBc]; omega
  have hyl : Y<B.cut := by dsimp [Y]; rw [hBc]; omega
  have hpbig : 4*x+4≤p := by dsimp [p,Y,t]; omega
  obtain ⟨g,hgc,hg0,hg1,hgl⟩ := TwoPointPath.exists_labeling_of_large p x hpbig
  have hp : 0<p := by omega
  let Q := B.leafTail g (.inl u) (pendantTip (L+2*t) hL') x Y rfl
    hBu hBr hxl hyl hgc hg0 hg1 hgl
  refine ⟨L+2*t+2*p, by omega, m+2*t+2*p+1, ⟨?_⟩⟩
  exact Q.pullback (leafTailPendantIso G r u (L+2*t) p hL' hp).symm

end ExactPath
