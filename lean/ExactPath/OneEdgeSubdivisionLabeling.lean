import ExactPath.LeafTailSeed

/-! Alpha labelings for two rooted graphs joined by a sufficiently long path.
This module controls labels; the connector graph isomorphisms are separate. -/
namespace ExactPath
universe u v
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
  {n m : ℕ}

/-- The marked vertex can always be put on the low side. -/
theorem exists_low_mark_labeling (f : AlphaLabeling G n) (r : V) :
    ∃ F : AlphaLabeling G n, (F.label r).val<F.cut := by
  by_cases h : (f.label r).val<f.cut
  · exact ⟨f,h⟩
  · refine ⟨f.complement, ?_⟩
    change (Fin.revPerm (f.label r)).val<n+1-f.cut
    rw [rev_value]
    have := (f.label r).isLt
    omega

/-- Appending an even path can retain the old attachment's low rank at the new tip. -/
theorem exists_rank_preserving_even_pendant (f : AlphaLabeling G n) (r : V)
    (hr : (f.label r).val<f.cut) (t : ℕ) (ht : (f.label r).val<t) :
    ∃ F : AlphaLabeling (pendantGraph G r (2*t)) (n+2*t),
      F.cut=f.cut+t ∧
      (F.label (pendantTip (2*t) (by omega))).val=(f.label r).val := by
  obtain ⟨g,hc,hf,hl⟩ := exists_even_high_path t (f.label r).val ht
  have hnum : n+(2*t-1)+1=n+2*t := by omega
  have hgraph := pendantGraph_eq_bridge G r (2*t) (by omega)
  have result : ∃ F : AlphaLabeling
      (bridgeGraph G (SimpleGraph.pathGraph (2*t)) r (pathFirst (by omega)))
      (n+(2*t-1)+1),
      F.cut=f.cut+t ∧
      (F.label (pendantTip (2*t) (by omega))).val=(f.label r).val := by
    refine ⟨f.blockJoin g r (pathFirst (by omega)) (by omega) hr, ?_, ?_⟩
    · change g.cut+f.cut=f.cut+t; omega
    · change (if (g.label (pathLast (by omega))).val<g.cut
        then (g.label (pathLast (by omega))).val
        else (g.label (pathLast (by omega))).val+(n+1)) = _
      rw [hl,if_pos (by omega)]
  rw [hnum,←hgraph] at result
  exact result

/-- Band reversal followed by complementation turns a low rank into the same
high-side offset. -/
theorem invertBands_complement_low_offset (f : AlphaLabeling G n) (r : V)
    (hr : (f.label r).val<f.cut) :
    (f.invertBands.complement.label r).val=
      f.invertBands.complement.cut+(f.label r).val := by
  change (Fin.revPerm (f.invertBands.label r)).val=n+1-f.cut+(f.label r).val
  rw [rev_value,AlphaLabeling.invertBands_label,if_pos hr]
  have := f.cut_le
  omega

/-- Any two alpha graphs admit all sufficiently large even numbers of internal
connector vertices, represented as a literal join of positive pendant tails. -/
theorem alpha_join_pendants_even_eventually (f : AlphaLabeling G n)
    (g : AlphaLabeling H m) (r : V) (w : W) :
    ∃ K, ∀ k, K≤k → k%2=0 →
      ∃ l j, ∃ (hl : 0<l) (hj : 0<j), l+j=k ∧
        Alpha (bridgeGraph (pendantGraph G r l) (pendantGraph H w j)
          (pendantTip l hl) (pendantTip j hj)) := by
  obtain ⟨f,hr⟩ := exists_low_mark_labeling f r
  obtain ⟨g,hw⟩ := exists_low_mark_labeling g w
  let x := (f.label r).val
  let y := (g.label w).val
  let s := f.cut+g.cut
  let t := g.cut+x+1
  let p := f.cut+y+1
  have ht : x<t := by dsimp [t]; omega
  have hp : y<p := by dsimp [p]; omega
  have htp : 0<2*t := by omega
  have hpp : 0<2*p := by omega
  obtain ⟨A,hAc,_,hAr⟩ := exists_amplified_pendant f r hr t ht
  obtain ⟨B,hBc,_,hBr⟩ := exists_amplified_pendant g w hw p hp
  have hAs : (A.label (pendantTip (2*t) htp)).val=s := by
    rw [hAr]; dsimp [s,t,x]; omega
  have hBs : (B.label (pendantTip (2*p) hpp)).val=s := by
    rw [hBr]; dsimp [s,p,y]; omega
  have hAlow : (A.label (pendantTip (2*t) htp)).val<A.cut := by
    rw [hAs,hAc]; dsimp [s,t]; omega
  have hBlow : (B.label (pendantTip (2*p) hpp)).val<B.cut := by
    rw [hBs,hBc]; dsimp [s,p]; omega
  refine ⟨2*t+2*p+2*(s+1), ?_⟩
  intro k hk he
  let q := (k-(2*t+2*p))/2
  have hq : s<q := by dsimp [q]; omega
  have hqpos : 0<2*q := by omega
  have hsize : 2*t+(2*p+2*q)=k := by dsimp [q]; omega
  obtain ⟨D,hDc,hDr⟩ := exists_rank_preserving_even_pendant B
    (pendantTip (2*p) hpp) hBlow q (by omega)
  let C := D.concatPendant H w (2*p) (2*q) hpp
  have hCp : 0<2*p+2*q := by omega
  have hCs : (C.label (pendantTip (2*p+2*q) hCp)).val=s := by
    change ((D.concatPendant H w (2*p) (2*q) hpp).label
      (pendantTip (2*p+2*q) hCp)).val=s
    rw [AlphaLabeling.concatPendant_tip H w (2*p) (2*q) hpp hqpos,hDr,hBs]
  have hClow : (C.label (pendantTip (2*p+2*q) hCp)).val<C.cut := by
    change _<D.cut
    rw [hCs,hDc]
    omega
  have hmark : (C.invertBands.complement.label
      (pendantTip (2*p+2*q) hCp)).val=
      C.invertBands.complement.cut+(A.label (pendantTip (2*t) htp)).val := by
    rw [invertBands_complement_low_offset C _ hClow,hCs,hAs]
  refine ⟨2*t,2*p+2*q,htp,hCp,hsize,(n+2*t)+(m+2*p+2*q)+1,⟨?_⟩⟩
  exact A.blockJoin C.invertBands.complement
    (pendantTip (2*t) htp) (pendantTip (2*p+2*q) hCp) hmark hAlow

/-- A sufficiently long odd append, followed by complementation, gives a low
far tip. The exact low rank remains that of the old attachment. -/
theorem exists_rank_preserving_odd_pendant (f : AlphaLabeling G n) (r : V)
    (hr : (f.label r).val<f.cut) (t : ℕ) (ht : 2*(f.label r).val<t) :
    ∃ F : AlphaLabeling (pendantGraph G r (2*t+1)) (n+(2*t+1)),
      (F.label (pendantTip (2*t+1) (by omega))).val=(f.label r).val ∧
      (F.label (pendantTip (2*t+1) (by omega))).val<F.cut := by
  obtain ⟨g,hc,hf,hl⟩ := exists_odd_high_path t (f.label r).val ht
  let A := (f.blockJoin g r (pathFirst (by omega)) (by omega) hr).complement
  have hgraph := pendantGraph_eq_bridge G r (2*t+1) (by omega)
  have result : ∃ F : AlphaLabeling
      (bridgeGraph G (SimpleGraph.pathGraph (2*t+1)) r (pathFirst (by omega)))
      (n+2*t+1),
      (F.label (pendantTip (2*t+1) (by omega))).val=(f.label r).val ∧
      (F.label (pendantTip (2*t+1) (by omega))).val<F.cut := by
    have hval : (A.label (pendantTip (2*t+1) (by omega))).val=(f.label r).val := by
      change (Fin.revPerm _).val = _
      rw [rev_value]
      change n+2*t+1-(if (g.label (pathLast (by omega))).val<g.cut
        then (g.label (pathLast (by omega))).val
        else (g.label (pathLast (by omega))).val+(n+1)) = _
      rw [hl,if_neg (by omega)]
      omega
    refine ⟨A,hval,?_⟩
    rw [hval]
    change (f.label r).val<n+2*t+1+1-(g.cut+f.cut)
    have := f.cut_le
    omega
  rw [hgraph]
  simpa only [Nat.add_assoc] using result

end ExactPath
