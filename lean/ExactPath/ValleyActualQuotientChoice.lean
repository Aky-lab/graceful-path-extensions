import ExactPath.ValleyActualQuotientAlpha
import ExactPath.SimultaneousApproximation

namespace ExactPath.ValleyPattern
open WeightedSpine
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G) (hG : G.IsTree) (hn : 0<P.walk.length)
  (hl : G.degree P.left=1) (hr : G.degree P.right=1) (hd : ∀v,G.degree v≤3)

/-- Choose the very same even approximation counts and actual midpoint alpha
quotient, at arbitrary scale/minimum-count/tolerance requirements. The root and
central edge depend only on the original source spine, before these choices. -/
theorem exists_actual_valley_quotient
    (weight : Sym2 V → ℝ) (hp : ∀e∈G.edgeSet,0<weight e)
    (hv : RealValleyList ((orderedSourceArms G P hG hn hl hr hd).map
      (fun a=>weight s(a.val,P.attachment G a)))) (hg : P.Guards G weight)
    (ε : ℝ) (hε : 0<ε) (B M : ℕ) :
    ∃K : ℕ,B<K ∧ ∃k : {v : V // v≠actualRoot G P hG} → ℕ,
      (∀e,M≤k e) ∧ (∀e,2≤k e) ∧ (∀e,Even (k e)) ∧
      (∀e, |(k e:ℝ)-(K:ℝ)*weight ((actualEncoding G P hG).edge e).val|<ε) ∧
      (∀e f,weight ((actualEncoding G P hG).edge e).val=
        weight ((actualEncoding G P hG).edge f).val → k e=k f) ∧
      ∃n,∃F : AlphaLabeling
        ((DecoratedContraction.layout (actualEncoding G P hG) (fun _=>0)
          (central G P hG hn) (central_parent G P hG hn)).quotient k) n,
        2*F.cut=n+1 ∧ F.cut=(n+1)/2 := by
  classical
  obtain ⟨N,hN⟩ := eventual_actual_valley_quotient G P hG hn hl hr hd weight hp hv hg
  obtain ⟨K,hK,k,hk,heven,herr,heq⟩ :=
    exists_large_simultaneous_even_approximation
      (fun e=>weight ((actualEncoding G P hG).edge e).val)
      (fun e=>hp _ ((actualEncoding G P hG).edge e).property)
      (min ε 1) (lt_min hε (by norm_num)) (max B N) (max M 2)
  have hk2 : ∀e,2≤k e := fun e=>(le_max_right M 2).trans (hk e)
  obtain ⟨n,F,hF⟩ := hN K ((le_max_right B N).trans hK.le) k hk2
    (fun e=>Nat.even_iff.mp (heven e)) (fun e=>by
      rw [abs_sub_comm]
      exact (herr e).le.trans (min_le_right ε 1))
  exact ⟨K,(le_max_left B N).trans_lt hK,k,
    fun e=>(le_max_left M 2).trans (hk e),hk2,heven,
    fun e=>(herr e).trans_le (min_le_left ε 1),heq,n,F,hF⟩

end ExactPath.ValleyPattern
