import ExactPath.SpiderCanonical
import ExactPath.SixArmShortCone

set_option maxHeartbeats 200000

namespace ExactPath.SixArmTransport
open SpiderCanonical

noncomputable def shortArmPerm : Equiv.Perm (Fin 5) :=
  Equiv.ofBijective (fun i => (![0,3,2,4,1] : Fin 5 → Fin 5) i) (by decide)

 theorem short_width (u : Fin 6 → ℕ) (i : Fin 6) :
    SixArmShortCone.widths u i=u (packetIndexPerm shortArmPerm i) := by
  fin_cases i <;> rfl

def shortDirection (u : Fin 6 → ℕ) (i : Fin 6) :
    SixArmShortCone.pieces u i ≃g SixArmShortCone.pieces u i :=
  if SixArmShortCone.high i then PathZero.reversal _ else SimpleGraph.Iso.refl

 theorem shortDirection_first (u : Fin 6 → ℕ) (hs : Monotone u) (hp : 0<u 0)
    (i : Fin 6) :
    shortDirection u i (pathFirst (by have := SixArmShortCone.widths_pos u hs hp i; omega)) =
      SixArmShortCone.port _ (SixArmShortCone.widths_pos u hs hp i) (SixArmShortCone.high i) := by
  unfold shortDirection SixArmShortCone.port
  cases he : SixArmShortCone.high i <;> simp only [Bool.false_eq_true,if_false,if_true]
  · rfl
  · apply Fin.ext
    change 2*SixArmShortCone.widths u i-(0+1)=2*SixArmShortCone.widths u i-1
    rfl

/-- Normalize the five packet orientations without changing the hub. -/
def shortOrientationIso (u : Fin 6 → ℕ) (hs : Monotone u) (hp : 0<u 0) :
    SpiderCanonical.graph (fun i => 2*SixArmShortCone.widths u i)
      (fun i => by change 0<2*SixArmShortCone.widths u i; have := SixArmShortCone.widths_pos u hs hp i; omega) ≃g
      SixArmShortCone.graph u hs hp := by
  refine { toEquiv := Equiv.sigmaCongrRight (fun i => (shortDirection u i).toEquiv), map_rel_iff' := ?_ }
  let hn : ∀ i,0<2*SixArmShortCone.widths u i := fun i => by
    have := SixArmShortCone.widths_pos u hs hp i; omega
  let E := packetCongrIso (shortDirection u)
    (SpiderCanonical.roots (fun i => 2*SixArmShortCone.widths u i) hn)
    (SpiderCanonical.ports (fun i => 2*SixArmShortCone.widths u i) hn)
  have hr : (fun i => shortDirection u 0
      (SpiderCanonical.roots (fun i => 2*SixArmShortCone.widths u i) hn i))=
      SixArmShortCone.roots u hp := by
    funext i
    rfl
  have hw : (fun i => shortDirection u i.succ
      (SpiderCanonical.ports (fun i => 2*SixArmShortCone.widths u i) hn i))=
      SixArmShortCone.ports u hs hp := by
    funext i
    exact shortDirection_first u hs hp i.succ
  intro a b
  have hh := E.map_rel_iff (a := a) (b := b)
  change (packetGraph (SixArmShortCone.Vertex u) (SixArmShortCone.pieces u)
    (fun i => shortDirection u 0 (SpiderCanonical.roots _ hn i))
    (fun i => shortDirection u i.succ (SpiderCanonical.ports _ hn i))).Adj
    ((Equiv.sigmaCongrRight (fun i => (shortDirection u i).toEquiv)) a)
    ((Equiv.sigmaCongrRight (fun i => (shortDirection u i).toEquiv)) b) ↔
    (SpiderCanonical.graph _ hn).Adj a b at hh
  rw [hr,hw] at hh
  exact hh

/-- Undo the fixed packet permutation, giving the six prescribed arms in order. -/
noncomputable def shortReindexIso (u : Fin 6 → ℕ) (hp : ∀ i,0<u i) :
    SpiderCanonical.graph (fun i => 2*SixArmShortCone.widths u i)
      (fun i => by change 0<2*SixArmShortCone.widths u i; rw [short_width]; have := hp (packetIndexPerm shortArmPerm i); omega) ≃g
      SpiderCanonical.sixGraph u hp := by
  let n : Fin 6 → ℕ := fun i => 2*u (packetIndexPerm shortArmPerm i)
  let hn : ∀ i,0<n i := fun i => by dsimp [n]; have := hp (packetIndexPerm shortArmPerm i); omega
  let hm : ∀ i,0<2*SixArmShortCone.widths u i := fun i => by
    rw [short_width]; have := hp (packetIndexPerm shortArmPerm i); omega
  have C := SpiderCanonical.castIso (fun i => 2*SixArmShortCone.widths u i) n hm hn
    (fun i => by dsimp [n]; rw [short_width])
  have E := packetReindexIso (SpiderCanonical.Vertex (fun i => 2*u i))
    (SpiderCanonical.pieces (fun i => 2*u i))
    (SpiderCanonical.roots (fun i => 2*u i) (fun i => by change 0<2*u i; have := hp i; omega))
    (SpiderCanonical.ports (fun i => 2*u i) (fun i => by change 0<2*u i; have := hp i; omega)) shortArmPerm
  exact C.trans E

/-- Isomorphism from the constructed packet graph to the canonical six-arm spider. -/
noncomputable def shortIso (u : Fin 6 → ℕ) (hs : Monotone u) (hp : ∀ i,0<u i) :
    SixArmShortCone.graph u hs (hp 0) ≃g SpiderCanonical.sixGraph u hp :=
  (shortOrientationIso u hs (hp 0)).symm.trans (shortReindexIso u hp)

 theorem short_graceful (u : Fin 6 → ℕ) (hs : Monotone u) (hp : ∀ i,0<u i)
    (hc : u 5<u 0+u 1) : Graceful (SpiderCanonical.sixGraph u hp) :=
  (graceful_iso_iff (shortIso u hs hp)).mp
    (SixArmShortCone.graceful_tree u hs (hp 0) hc).2

theorem shortOrientationIso_hub (u : Fin 6 → ℕ) (hs : Monotone u) (hp : 0<u 0) :
    shortOrientationIso u hs hp ⟨0,pathFirst (by change 0<2*u 0; omega)⟩ =
      SixArmShortCone.hub u hp := by
  rfl

theorem shortReindexIso_hub (u : Fin 6 → ℕ) (hp : ∀ i,0<u i) :
    shortReindexIso u hp ⟨0,pathFirst (by change 0<2*u 0; have := hp 0; omega)⟩ =
      SpiderCanonical.sixHub u hp := by
  unfold shortReindexIso
  simp only [RelIso.trans_apply]
  rw [show (⟨0,pathFirst _⟩ : Σ i,Fin (2*SixArmShortCone.widths u i)) =
    SpiderCanonical.hub _ (fun i => by change 0<2*SixArmShortCone.widths u i; rw [short_width]; have := hp (packetIndexPerm shortArmPerm i); omega) from rfl, SpiderCanonical.castIso_hub]
  rfl

theorem shortIso_hub (u : Fin 6 → ℕ) (hs : Monotone u) (hp : ∀ i,0<u i) :
    shortIso u hs hp (SixArmShortCone.hub u (hp 0)) =
      SpiderCanonical.sixHub u hp := by
  have hh := congrArg (shortOrientationIso u hs (hp 0)).symm
    (shortOrientationIso_hub u hs (hp 0))
  simp only [RelIso.symm_apply_apply] at hh
  change shortReindexIso u hp ((shortOrientationIso u hs (hp 0)).symm (SixArmShortCone.hub u (hp 0))) = _
  exact (congrArg (shortReindexIso u hp) hh.symm).trans (shortReindexIso_hub u hp)

theorem short_graceful_zero (u : Fin 6 → ℕ) (hs : Monotone u) (hp : ∀ i,0<u i)
    (hc : u 5<u 0+u 1) :
    ∃ f : GracefulLabeling (SpiderCanonical.sixGraph u hp) (2*(∑ i,u i)-1),
      (f.label (SpiderCanonical.sixHub u hp)).val=0 := by
  obtain ⟨f,hf⟩ := SixArmShortCone.graceful_zero_standard u hs (hp 0) hc
  refine ⟨f.pullback (shortIso u hs hp).symm,?_⟩
  change (f.label ((shortIso u hs hp).symm (SpiderCanonical.sixHub u hp))).val=0
  have hh := congrArg (shortIso u hs hp).symm (shortIso_hub u hs hp)
  simp only [RelIso.symm_apply_apply] at hh
  exact (congrArg (fun x => (f.label x).val) hh.symm).trans hf

theorem short_tree (u : Fin 6 → ℕ) (hs : Monotone u) (hp : ∀ i,0<u i)
    (hc : u 5<u 0+u 1) : (SpiderCanonical.sixGraph u hp).IsTree :=
  (shortIso u hs hp).isTree_iff.mp (SixArmShortCone.isTree u hs (hp 0) hc)

end ExactPath.SixArmTransport
