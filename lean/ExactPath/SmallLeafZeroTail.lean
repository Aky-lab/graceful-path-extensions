import ExactPath.BlockJoin
import ExactPath.TailConcatenation
import ExactPath.BandInversion

namespace ExactPath.SmallLeafZeroTail
universe u

noncomputable def singletonGraceful : GracefulLabeling (⊥ : SimpleGraph (Fin 1)) 0 where
  label := Equiv.refl _
  colors := by
    letI : IsEmpty ((⊥ : SimpleGraph (Fin 1)).edgeSet) :=
      ⟨fun e => by simpa using e.property⟩
    exact Equiv.equivOfIsEmpty _ _
  edge_length e := by simpa using e.property

noncomputable def singletonHigh : AlphaLabeling (⊥ : SimpleGraph (Fin 1)) 0 where
  toGracefulLabeling := singletonGraceful
  cut := 0
  cut_le := by omega
  cross _ _ h := False.elim h

variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

theorem pendant_one (r : V) : pendantGraph G r 1 =
    bridgeGraph G (⊥ : SimpleGraph (Fin 1)) r 0 := by
  rw [pendantGraph_eq_bridge G r 1 (by decide)]
  have he : SimpleGraph.pathGraph 1 = (⊥ : SimpleGraph (Fin 1)) := by
    ext a b; fin_cases a; fin_cases b; simp [SimpleGraph.pathGraph_adj]
  rw [he]
  rfl

/-- Append the new maximum at zero, then complement so the new tip is zero. -/
theorem graceful_step (f : GracefulLabeling G n) (r : V) (hz : (f.label r).val=0) :
    ∃ F : GracefulLabeling (pendantGraph G r 1) (n+1),
      (F.label (pendantTip 1 (by decide))).val=0 := by
  let F := (f.blockJoin singletonHigh r 0 (by change 0=0+(f.label r).val; omega)).complement
  have ht : (F.label (.inr 0)).val=0 := by
    change (Fin.revPerm ((f.blockJoin singletonHigh r 0 _).label (.inr 0))).val=0
    rw [rev_value]
    change n+0+1-(blockLabel f singletonHigh (.inr 0)).val=0
    rw [blockLabel_inr]
    simp [singletonHigh,singletonGraceful]
  rw [pendant_one r]
  exact ⟨F,ht⟩

/-- The same step preserves alpha and keeps its new cut positive. -/
theorem alpha_step (f : AlphaLabeling G n) (r : V) (hz : (f.label r).val=0)
    (hc : 0<f.cut) :
    ∃ F : AlphaLabeling (pendantGraph G r 1) (n+1),
      0<F.cut ∧ F.cut=n+2-f.cut ∧ (F.label (pendantTip 1 (by decide))).val=0 := by
  let F := (f.blockJoin singletonHigh r 0 (by change 0=0+(f.label r).val; omega)
    (by omega)).complement
  have ht : (F.label (.inr 0)).val=0 := by
    change (Fin.revPerm ((f.toGracefulLabeling.blockJoin singletonHigh r 0 (by change 0=0+(f.label r).val; omega)).label (.inr 0))).val=0
    rw [rev_value]
    change n+0+1-(blockLabel f.toGracefulLabeling singletonHigh (.inr 0)).val=0
    rw [blockLabel_inr]
    simp [singletonHigh,singletonGraceful]
  have hcut : 0<F.cut := by
    change 0<n+0+1+1-(0+f.cut)
    have := f.cut_le
    omega
  rw [pendant_one r]
  exact ⟨F,hcut,by change n+0+1+1-(0+f.cut)=n+2-f.cut; omega,ht⟩

/-- A pendant path of any positive length can grow from a zero mark, with
its actual terminal vertex still labeled zero. -/
theorem graceful_tail (f : GracefulLabeling G n) (r : V) (hz : (f.label r).val=0)
    (k : ℕ) : ∃ F : GracefulLabeling (pendantGraph G r (k+1)) (n+(k+1)),
      (F.label (pendantTip (k+1) (by omega))).val=0 := by
  induction k with
  | zero => exact graceful_step f r hz
  | succ k ih =>
    obtain ⟨F,hF⟩ := ih
    obtain ⟨A,hA⟩ := graceful_step F (pendantTip (k+1) (by omega)) hF
    let E := pendantConcatIso G r (k+1) 1 (by omega)
    let B := A.pullback E.symm
    have ht : (B.label (pendantTip (k+1+1) (by omega))).val=0 := by
      have hh := congrArg E.symm (pendantConcatIso_tip G r (k+1) 1 (by omega) (by omega))
      change E.symm (E (pendantTip 1 (by omega)))=E.symm _ at hh
      simp only [RelIso.symm_apply_apply] at hh
      change (A.label (E.symm (pendantTip (k+1+1) (by omega)))).val=0
      exact (congrArg (fun x => (A.label x).val) hh.symm).trans hA
    have hn : n+(k+1)+1=n+(k+1+1) := by omega
    have result : ∃ C : GracefulLabeling (pendantGraph G r (k+1+1)) (n+(k+1)+1),
      (C.label (pendantTip (k+1+1) (by omega))).val=0 := ⟨B,ht⟩
    rw [hn] at result
    exact result

/-- Alpha version of zero-tip extension, retaining a positive cut. -/
theorem alpha_tail (f : AlphaLabeling G n) (r : V) (hz : (f.label r).val=0)
    (hc : 0<f.cut) (k : ℕ) :
    ∃ F : AlphaLabeling (pendantGraph G r (k+1)) (n+(k+1)),
      0<F.cut ∧ (F.label (pendantTip (k+1) (by omega))).val=0 := by
  induction k with
  | zero =>
    obtain ⟨F,hcF,_,hF⟩ := alpha_step f r hz hc
    exact ⟨F,hcF,hF⟩
  | succ k ih =>
    obtain ⟨F,hcF,hF⟩ := ih
    obtain ⟨A,hcA,_,hA⟩ := alpha_step F (pendantTip (k+1) (by omega)) hF hcF
    let E := pendantConcatIso G r (k+1) 1 (by omega)
    let B := A.pullback E.symm
    have ht : (B.label (pendantTip (k+1+1) (by omega))).val=0 := by
      have hh := congrArg E.symm (pendantConcatIso_tip G r (k+1) 1 (by omega) (by omega))
      change E.symm (E (pendantTip 1 (by omega)))=E.symm _ at hh
      simp only [RelIso.symm_apply_apply] at hh
      change (A.label (E.symm (pendantTip (k+1+1) (by omega)))).val=0
      exact (congrArg (fun x => (A.label x).val) hh.symm).trans hA
    have hcB : 0<B.cut := hcA
    have hn : n+(k+1)+1=n+(k+1+1) := by omega
    have result : ∃ C : AlphaLabeling (pendantGraph G r (k+1+1)) (n+(k+1)+1),
      0<C.cut ∧ (C.label (pendantTip (k+1+1) (by omega))).val=0 := ⟨B,hcB,ht⟩
    rw [hn] at result
    exact result

/-- Exact cut after repeatedly appending a maximum and complementing. -/
def tailCut (n c : ℕ) : ℕ → ℕ
  | 0 => c
  | k+1 => n+k+2-tailCut n c k

theorem alpha_tail_cut (f : AlphaLabeling G n) (r : V) (hz : (f.label r).val=0)
    (hc : 0<f.cut) (k : ℕ) :
    ∃ F : AlphaLabeling (pendantGraph G r (k+1)) (n+(k+1)),
      0<F.cut ∧ F.cut=tailCut n f.cut (k+1) ∧
      (F.label (pendantTip (k+1) (by omega))).val=0 := by
  induction k with
  | zero => exact alpha_step f r hz hc
  | succ k ih =>
    obtain ⟨F,hcF,hcutF,hF⟩ := ih
    obtain ⟨A,hcA,hcutA,hA⟩ := alpha_step F (pendantTip (k+1) (by omega)) hF hcF
    let E := pendantConcatIso G r (k+1) 1 (by omega)
    let B := A.pullback E.symm
    have ht : (B.label (pendantTip (k+1+1) (by omega))).val=0 := by
      have hh := congrArg E.symm (pendantConcatIso_tip G r (k+1) 1 (by omega) (by omega))
      change E.symm (E (pendantTip 1 (by omega)))=E.symm _ at hh
      simp only [RelIso.symm_apply_apply] at hh
      change (A.label (E.symm (pendantTip (k+1+1) (by omega)))).val=0
      exact (congrArg (fun x => (A.label x).val) hh.symm).trans hA
    have hcutB : B.cut=tailCut n f.cut (k+1+1) := by
      change A.cut=n+(k+1)+2-tailCut n f.cut (k+1)
      rw [hcutA,hcutF]
    have result : ∃ C : AlphaLabeling (pendantGraph G r (k+1+1)) (n+(k+1)+1),
      0<C.cut ∧ C.cut=tailCut n f.cut (k+1+1) ∧
      (C.label (pendantTip (k+1+1) (by omega))).val=0 := ⟨B,hcA,hcutB,ht⟩
    have hn : n+(k+1)+1=n+(k+1+1) := by omega
    rw [hn] at result
    exact result

theorem tailCut_even (n c k : ℕ) (hc : c≤n+1) : tailCut n c (2*k)=c+k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega,tailCut,tailCut,ih]
    omega

theorem tailCut_odd (n c k : ℕ) (hc : c≤n+1) :
    tailCut n c (2*k+1)=n+k+2-c := by
  rw [tailCut,tailCut_even n c k hc]
  omega

end ExactPath.SmallLeafZeroTail
