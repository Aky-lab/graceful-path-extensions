import ExactPath.PathZeroOddCentral
import ExactPath.SpiderEvenTriple

namespace ExactPath.PathZero

/-- Every junction of two even arms of width at least two has an actual
alpha path labeling with that junction zero, including equal arms. -/
theorem even_arms (u v : ℕ) (hu : 2≤u) (hv : 2≤v) :
    ∃ f : AlphaLabeling (SimpleGraph.pathGraph (2*(u+v)+1)) (2*(u+v)),
      f.cut=u+v+1 ∧ (f.label ⟨2*u,by omega⟩).val=0 := by
  by_cases h : u=v
  · subst v
    obtain ⟨g,hg,hg0⟩ := odd_central_order u hu
    have hn : 0<(2*u+1)+2*u := by omega
    have main : ∀ hj : 2*u<(2*u+1)+2*u,
        ∃ f : AlphaLabeling (SimpleGraph.pathGraph ((2*u+1)+2*u))
            ((2*u+1)+2*u-1),
          f.cut=u+u+1 ∧ (f.label ⟨2*u,hj⟩).val=0 := by
      intro hj
      refine ⟨(hg.toAlphaIndexing hn).toAlphaLabeling,by change 2*u+1=u+u+1; omega,?_⟩
      rw [IsAlphaPathOrder.toAlphaLabeling_value]
      simp [hg0]
    rw [show (2*u+1)+2*u=2*(u+u)+1 by omega,
      show 2*(u+u)+1-1=2*(u+u) by omega] at main
    exact main (by omega)
  · exact odd_unequal_even_arms u v h

end ExactPath.PathZero
namespace ExactPath.SpiderEvenTriple

/-- All non-symmetric triples of sorted even arm widths at least two.
Unlike the earlier unequal-short-arm theorem, this includes equal shorter arms. -/
theorem graceful_zero_nonsymmetric (u v w : ℕ)
    (hu : 2≤u) (huv : u≤v) (hvw : v≤w) (huw : u<w) :
    ∃ f : GracefulLabeling (graph u v w (by omega))
      (2*w-1+2*(u+v)+1), (f.label (hub u v w)).val=0 := by
  obtain ⟨g,hcut,hzero⟩ := PathZero.even_arms u v hu (by omega)
  exact even_attachment g _ hzero (by omega) w (by omega)

end ExactPath.SpiderEvenTriple
