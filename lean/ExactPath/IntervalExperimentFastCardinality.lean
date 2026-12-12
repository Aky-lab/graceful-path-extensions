import ExactPath.IntervalExperimentFastClosureBridge

namespace ExactPath.IntervalExperiment.Kernel
set_option maxHeartbeats 0

/-- Extend an independently checked literal prefix using cached canonical
witnesses. The premise about smaller stages cannot assume the target stage. -/
theorem keysSound_fast_extension (C : Nat → KeyTree) (W : Nat → FastWitnessTree)
    (K₀ K : Nat) (hK : K≤16)
    (hprefix : ∀ n,n≤K₀ → ExactPath.IntervalExperiment.KeysSound (fun j=>(C j).toPublic) n)
    (hfamily : ∀ n,K₀<n → n≤K → C n=(W n).forget)
    (hchecks : ∀ n,K₀<n → n≤K → (W n).checkAll C n=true) :
    ∀ n,n≤K → ExactPath.IntervalExperiment.KeysSound (fun j=>(C j).toPublic) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hp : n≤K₀
    · exact hprefix n hp
    have hprev : ∀ k,k<n → ExactPath.IntervalExperiment.KeysSound (fun j=>(C j).toPublic) k :=
      fun k hk=>ih k hk (by omega)
    have hs := FastWitnessTree.checkAll_sound (by omega : n≤16) hprev (hchecks n (by omega) hn)
    intro code hc
    have hm : code∈(W n).forget.toPublic.keys := by simpa only [←hfamily n (by omega) hn] using hc
    have hh := hs code hm
    simpa only [decodeOrder_eq,orderCode_eq] using hh

/-- The new stages preserve every join and both reflections, not merely the
listed successful derivations. The previous prefix remains unchanged. -/
theorem complete_fast_extension (C : Nat → KeyTree) (I : Nat → MaskIndex)
    (K₀ K : Nat) (hbase : 1≤K₀) (hK : K≤16)
    (hprefix : ∀ n,n≤K₀ → ∀ es,ExactPath.IntervalExperiment.Reachable n es →
      ExactPath.IntervalExperiment.orderCode es∈(C n).toPublic.keys)
    (hsound : ∀ n,n≤K → ExactPath.IntervalExperiment.KeysSound (fun j=>(C j).toPublic) n)
    (hindex : ∀ n,K₀<n → n≤K → (I n).checkAll C n=true)
    (hclosed : ∀ n,K₀<n → n≤K → shiftClosureCheck C (fun j=>(I j).forget) n=true) :
    ∀ n,n≤K → ∀ es,ExactPath.IntervalExperiment.Reachable n es →
      ExactPath.IntervalExperiment.orderCode es∈(C n).toPublic.keys := by
  intro n hn es he
  induction he with
  | singleton => exact hprefix 1 hbase [] .singleton
  | @join n size outer inside cut hs hsize hout hin hc flip ihout ihin =>
    by_cases hp : n≤K₀
    · exact hprefix n hp _ (.join hs hsize hout hin hc flip)
    · exact shiftClosure_complete flip (by omega) hs hsize hout hin
        (ihout (by omega)) (ihin (by omega)) hc (hsound n hn)
        (hindex n (by omega) hn) (hclosed n (by omega) hn)

/-- The finite endpoint concerns the literal recursive rank orders. Its
hypotheses separately check witness soundness, the entire recursive closure,
secondary-index equations, and strict uniqueness of the literal keys. -/
theorem reachable_card_of_fast_extension (C : Nat → KeyTree) (W : Nat → FastWitnessTree)
    (I : Nat → MaskIndex) (K₀ K n lo hi : Nat) (hbase : 1≤K₀) (hK : K≤16) (hn : n≤K)
    (hprefixSound : ∀ j,j≤K₀ → ExactPath.IntervalExperiment.KeysSound (fun k=>(C k).toPublic) j)
    (hprefixComplete : ∀ j,j≤K₀ → ∀ es,ExactPath.IntervalExperiment.Reachable j es →
      ExactPath.IntervalExperiment.orderCode es∈(C j).toPublic.keys)
    (hfamily : ∀ j,K₀<j → j≤K → C j=(W j).forget)
    (hwitness : ∀ j,K₀<j → j≤K → (W j).checkAll C j=true)
    (hindex : ∀ j,K₀<j → j≤K → (I j).checkAll C j=true)
    (hclosed : ∀ j,K₀<j → j≤K → shiftClosureCheck C (fun k=>(I k).forget) j=true)
    (hordered : (C n).check lo hi=true) :
    Nat.card {es : ExactPath.IntervalExperiment.Order // ExactPath.IntervalExperiment.Reachable n es}=
      (C n).size := by
  have hs := keysSound_fast_extension C W K₀ K hK hprefixSound hfamily hwitness
  have hc := complete_fast_extension C I K₀ K hbase hK hprefixComplete hs hindex hclosed
  have hu : (C n).toPublic.check lo hi=true := by rw [KeyTree.public_check]; exact hordered
  have result := ExactPath.IntervalExperiment.reachable_card_of_certificates
    (fun k=>(C k).toPublic) n (by omega) (hs n hn) (hc n hn)
    (ExactPath.IntervalExperiment.KeyTree.check_sound hu).1
  simpa only [KeyTree.public_size] using result

#print axioms reachable_card_of_fast_extension
end ExactPath.IntervalExperiment.Kernel
