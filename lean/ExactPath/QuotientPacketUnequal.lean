import ExactPath.QuotientPacketLift

namespace ExactPath.QuotientPacket

variable {I : Type*} {Q : SimpleGraph I} {h : ℕ}

def minimumOrder (g : GracefulLabeling Q h) (k : I → ℕ) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (h+1) => k (g.label.symm j))

def maximumOrder (g : GracefulLabeling Q h) (k : I → ℕ) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (h+1) => k (g.label.symm j))

 theorem minimumOrder_le (g : GracefulLabeling Q h) (k : I → ℕ) (i : I) :
    minimumOrder g k≤k i := by
  have hh := Finset.inf'_le (fun j : Fin (h+1) => k (g.label.symm j))
    (Finset.mem_univ (g.label i))
  simpa [minimumOrder] using hh

 theorem le_maximumOrder (g : GracefulLabeling Q h) (k : I → ℕ) (i : I) :
    k i≤maximumOrder g k := by
  have hh := Finset.le_sup' (fun j : Fin (h+1) => k (g.label.symm j))
    (Finset.mem_univ (g.label i))
  simpa [maximumOrder] using hh

/-- The exact min/max convention in the unequal-path theorem:
`A=floor(min k/2)` and `D=ceil((max k-min k+1)/2)`. -/
def halfMinimum (g : GracefulLabeling Q h) (k : I → ℕ) : ℕ := minimumOrder g k/2

def halfSpread (g : GracefulLabeling Q h) (k : I → ℕ) : ℕ :=
  (maximumOrder g k-minimumOrder g k+2)/2

 theorem unequal_width_bounds (g : GracefulLabeling Q h) (k : I → ℕ) (i : I) :
    halfMinimum g k≤k i/2 ∧ (k i+1)/2≤halfMinimum g k+halfSpread g k := by
  have hlo := minimumOrder_le g k i
  have hhi := le_maximumOrder g k i
  unfold halfMinimum halfSpread
  omega

/-- Full arbitrary gracefully labeled quotient lifting at the exact published
finite bound. The large-order hypothesis alone guarantees nonempty paths. -/
theorem unequal_path_packet_lift (g : GracefulLabeling Q h) (hQ : Q.IsTree)
    (k : I → ℕ) (p : Ports Q (fun _ => Bool))
    (hlarge : 8*(h+1)*(2*(h+1)+1)*halfSpread g k+16≤halfMinimum g k) :
    ∃ hk : ∀ i,0<k i,
      (graph Q (fun i => Fin (k i)) (fun i => SimpleGraph.pathGraph (k i))
        (p.map (fun i => pathTip (k i) (hk i)))).IsTree ∧
      Graceful (graph Q (fun i => Fin (k i)) (fun i => SimpleGraph.pathGraph (k i))
        (p.map (fun i => pathTip (k i) (hk i)))) := by
  have hk : ∀ i,0<k i := by
    intro i
    have hh := (unequal_width_bounds g k i).1
    omega
  letI : Fintype I := Fintype.ofEquiv _ g.label.symm
  refine ⟨hk,path_packet_isTree hQ k hk p,?_⟩
  exact robust_path_lift g hQ k hk p (halfMinimum g k) (halfSpread g k) hlarge
    (fun i => (unequal_width_bounds g k i).1)
    (fun i => (unequal_width_bounds g k i).2)

end ExactPath.QuotientPacket
