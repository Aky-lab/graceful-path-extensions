import ExactPath.IntervalExperimentEncoding

namespace ExactPath.IntervalExperiment

/-- Decode a fixed number of edge digits. Malformed codes have a total decoding;
certificates separately establish equality to an actual generated order. -/
def decodeOrder : ℕ → ℕ → Order
  | 0, _ => []
  | n+1, code =>
    let digit := code % 257 - 1
    (digit/16,digit%16) :: decodeOrder n (code/257)

@[simp] theorem decodeOrder_length (n code : ℕ) : (decodeOrder n code).length=n := by
  induction n generalizing code with
  | zero => rfl
  | succ n ih => simp [decodeOrder, ih]

theorem decodeOrder_small (n code : ℕ) : SmallEndpoints (decodeOrder n code) := by
  induction n generalizing code with
  | zero => simp [decodeOrder, SmallEndpoints]
  | succ n ih =>
    intro e he
    simp only [decodeOrder, List.mem_cons] at he
    rcases he with rfl | he
    · have hh : code%257<257 := Nat.mod_lt _ (by decide)
      constructor
      · dsimp; omega
      · dsimp; omega
    · exact ih _ e he

/-- Exact inverse on all endpoint-bounded edge lists, independent of sortedness,
normalization, or any finite collision search. -/
theorem decodeOrder_code {es : Order} (h : SmallEndpoints es) :
    decodeOrder es.length (orderCode es)=es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he := h e (by simp)
    have ht : SmallEndpoints es := fun x hx => h x (by simp [hx])
    have hdigit : (1+16*e.1+e.2+257*orderCode es)%257-1=16*e.1+e.2 := by omega
    have hrest : (1+16*e.1+e.2+257*orderCode es)/257=orderCode es := by omega
    simp only [List.length_cons, orderCode, decodeOrder, hdigit, hrest]
    rw [ih ht]
    have heq : ((16*e.1+e.2)/16,(16*e.1+e.2)%16)=e := Prod.ext (by omega) (by omega)
    rw [heq]

end ExactPath.IntervalExperiment
