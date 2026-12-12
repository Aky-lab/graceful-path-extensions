import ExactPath.SmallLeafZeroTail
import ExactPath.StarConnectorGraph

namespace ExactPath.SmallLeafZeroConnector
universe u
variable {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} {n m : ℕ}

/-- Reversing both alpha bands and complementing turns zero into the least high rank. -/
theorem zero_to_high (f : AlphaLabeling G n) (r : V)
    (hz : (f.label r).val=0) (hc : 0<f.cut) :
    (f.invertBands.complement.label r).val=f.invertBands.complement.cut := by
  change (Fin.revPerm (f.invertBands.label r)).val=n+1-f.cut
  rw [rev_value,AlphaLabeling.invertBands_label]
  simp only [bandReverseEquiv_val,hz]
  rw [if_pos hc]
  have := f.cut_le
  omega

def bridgeSwap (G : SimpleGraph V) (H : SimpleGraph W) (r : V) (s : W) :
    bridgeGraph G H r s ≃g bridgeGraph H G s r where
  toEquiv := Equiv.sumComm _ _
  map_rel_iff' := by
    intro a b
    cases a <;> cases b <;> simp [and_comm]

/-- A single literal bridge joins any zero-rooted graceful graph to a zero-rooted alpha graph. -/
noncomputable def graceful_join (f : GracefulLabeling G n) (g : AlphaLabeling H m)
    (r : V) (s : W) (hf : (f.label r).val=0) (hg : (g.label s).val=0)
    (hc : 0<g.cut) : GracefulLabeling (bridgeGraph G H r s) (n+m+1) :=
  f.blockJoin g.invertBands.complement r s (by rw [zero_to_high g s hg hc,hf]; omega)

noncomputable def alpha_join (f : AlphaLabeling G n) (g : AlphaLabeling H m)
    (r : V) (s : W) (hf : (f.label r).val=0) (hg : (g.label s).val=0)
    (hcf : 0<f.cut) (hcg : 0<g.cut) : AlphaLabeling (bridgeGraph G H r s) (n+m+1) :=
  f.blockJoin g.invertBands.complement r s (by rw [zero_to_high g s hg hcg,hf]; omega)
    (by omega)

theorem graceful_end (f : GracefulLabeling G n) (r : V) (hz : (f.label r).val=0)
    (k : ℕ) : ∃ F : GracefulLabeling (pendantGraph G r k) (n+k),
      (F.label (pendantEnd r k)).val=0 := by
  cases k with
  | zero => exact ⟨f.pullback (pendantZeroIso G r),hz⟩
  | succ k => exact SmallLeafZeroTail.graceful_tail f r hz k

theorem alpha_end (f : AlphaLabeling G n) (r : V) (hz : (f.label r).val=0)
    (hc : 0<f.cut) (k : ℕ) : ∃ F : AlphaLabeling (pendantGraph G r k) (n+k),
      0<F.cut ∧ (F.label (pendantEnd r k)).val=0 := by
  cases k with
  | zero => exact ⟨f.pullback (pendantZeroIso G r),hc,hz⟩
  | succ k => exact SmallLeafZeroTail.alpha_tail f r hz hc k

/-- Every prescribed connector length, including a direct edge, retains all old vertices. -/
theorem graceful_connector (f : GracefulLabeling G n) (g : AlphaLabeling H m)
    (r : V) (s : W) (hf : (f.label r).val=0) (hg : (g.label s).val=0)
    (hc : 0<g.cut) (k : ℕ) :
    Nonempty (GracefulLabeling (connectorGraph G H r s k) (n+m+k+1)) := by
  obtain ⟨F,hF⟩ := graceful_end f r hf k
  let A := graceful_join F g (pendantEnd r k) s hF hg hc
  let E := ((bridgeSwap (pendantGraph G r k) H (pendantEnd r k) s).trans
    (connectorPendantBridgeIso H G s r k)).trans (connectorSwapIso H G s r k)
  have hh : Nonempty (GracefulLabeling (connectorGraph G H r s k) (n+k+m+1)) :=
    ⟨A.pullback E.symm⟩
  simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

theorem alpha_connector (f : AlphaLabeling G n) (g : AlphaLabeling H m)
    (r : V) (s : W) (hf : (f.label r).val=0) (hg : (g.label s).val=0)
    (hcf : 0<f.cut) (hcg : 0<g.cut) (k : ℕ) :
    Nonempty (AlphaLabeling (connectorGraph G H r s k) (n+m+k+1)) := by
  obtain ⟨F,hcF,hF⟩ := alpha_end f r hf hcf k
  let A := alpha_join F g (pendantEnd r k) s hF hg hcF hcg
  let E := ((bridgeSwap (pendantGraph G r k) H (pendantEnd r k) s).trans
    (connectorPendantBridgeIso H G s r k)).trans (connectorSwapIso H G s r k)
  have hh : Nonempty (AlphaLabeling (connectorGraph G H r s k) (n+k+m+1)) :=
    ⟨A.pullback E.symm⟩
  simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

theorem alpha_end_cut (f : AlphaLabeling G n) (r : V) (hz : (f.label r).val=0)
    (hc : 0<f.cut) (k : ℕ) : ∃ F : AlphaLabeling (pendantGraph G r k) (n+k),
      0<F.cut ∧ F.cut=SmallLeafZeroTail.tailCut n f.cut k ∧
      (F.label (pendantEnd r k)).val=0 := by
  cases k with
  | zero => exact ⟨f.pullback (pendantZeroIso G r),hc,rfl,hz⟩
  | succ k => exact SmallLeafZeroTail.alpha_tail_cut f r hz hc k

/-- Exact midpoint accounting is preserved through the literal connector transport. -/
theorem alpha_connector_cut (f : AlphaLabeling G n) (g : AlphaLabeling H m)
    (r : V) (s : W) (hf : (f.label r).val=0) (hg : (g.label s).val=0)
    (hcf : 0<f.cut) (hcg : 0<g.cut) (k : ℕ) :
    ∃ A : AlphaLabeling (connectorGraph G H r s k) (n+m+k+1),
      A.cut=(m+1-g.cut)+SmallLeafZeroTail.tailCut n f.cut k := by
  obtain ⟨F,hcF,hcutF,hF⟩ := alpha_end_cut f r hf hcf k
  let A := alpha_join F g (pendantEnd r k) s hF hg hcF hcg
  let E := ((bridgeSwap (pendantGraph G r k) H (pendantEnd r k) s).trans
    (connectorPendantBridgeIso H G s r k)).trans (connectorSwapIso H G s r k)
  have hh : ∃ B : AlphaLabeling (connectorGraph G H r s k) (n+k+m+1),
      B.cut=(m+1-g.cut)+SmallLeafZeroTail.tailCut n f.cut k := by
    refine ⟨A.pullback E.symm,?_⟩
    change (m+1-g.cut)+F.cut=_
    rw [hcutF]
  have hn : n+k+m+1=n+m+k+1 := by omega
  rw [hn] at hh
  exact hh

end ExactPath.SmallLeafZeroConnector
