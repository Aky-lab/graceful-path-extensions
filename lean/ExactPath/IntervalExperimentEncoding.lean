import ExactPath.IntervalExperimentNormalization

namespace ExactPath.IntervalExperiment

/-- A prefix-free base-257 encoding, with edge digits in 1,...,256. This is an
injective serialization on bounded endpoints, not a hash. -/
def orderCode : Order → ℕ
  | [] => 0
  | e::es => 1+16*e.1+e.2+257*orderCode es

def SmallEndpoints (es : Order) : Prop := ∀ e ∈ es, e.1<16 ∧ e.2<16

theorem orderCode_injective {es fs : Order}
    (he : SmallEndpoints es) (hf : SmallEndpoints fs)
    (h : orderCode es=orderCode fs) : es=fs := by
  induction es generalizing fs with
  | nil =>
    cases fs with
    | nil => rfl
    | cons f fs => simp only [orderCode] at h; omega
  | cons e es ih =>
    cases fs with
    | nil => simp only [orderCode] at h; omega
    | cons f fs =>
      have he0 := he e (by simp)
      have hf0 := hf f (by simp)
      have he1 : SmallEndpoints es := fun x hx => he x (by simp [hx])
      have hf1 : SmallEndpoints fs := fun x hx => hf x (by simp [hx])
      have hh := h
      simp only [orderCode] at hh
      have htail : orderCode es=orderCode fs := by omega
      have hedge : e=f := Prod.ext (by omega) (by omega)
      exact congrArg₂ List.cons hedge (ih he1 hf1 htail)

/-- No duplicate literal orders can hide behind a common encoded number. -/
theorem orderCode_injOn (s : Set Order) (hs : ∀ e∈s, SmallEndpoints e) :
    Set.InjOn orderCode s := fun _ he _ hf h => orderCode_injective (hs _ he) (hs _ hf) h

end ExactPath.IntervalExperiment
