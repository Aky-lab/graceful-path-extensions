import ExactPath.IntervalExperimentProcedure

namespace ExactPath.IntervalExperiment

set_option maxHeartbeats 0

instance edgeLawfulEqOrd : Std.LawfulEqOrd Edge where
  compare_self := by
    intro a
    simp [Prod.Lex.compare_def, compareLex, compareOn]
  eq_of_compare := by
    intro a b h
    have hh : a.1=b.1 ∧ a.2=b.2 := by
      simpa [Prod.Lex.compare_def, compareLex, compareOn, Ordering.then_eq_eq] using h
    exact Prod.ext hh.1 hh.2

@[simp] theorem mem_grow (states : ℕ → List Order) (n : ℕ) (e : Order) :
    e ∈ (grow states n).toList ↔ e ∈ outputs states n := by
  unfold grow
  rw [Std.TreeSet.mem_toList, Std.TreeSet.mem_ofList]
  simp

/-- This is set membership in the literal recursive procedure, not validity of
a selected collection of witnesses. -/
theorem mem_outputs (states : ℕ → List Order) (n : ℕ) (e : Order) :
    e ∈ outputs states n ↔
      ∃ size ∈ (List.range n).drop 1, ∃ outer ∈ states (n-size),
        ∃ cut ∈ cuts outer size, ∃ inside ∈ states size,
          e = join outer inside size cut false ∨ e = join outer inside size cut true := by
  simp [outputs, List.mem_flatMap]

theorem mem_sizes {n size : ℕ} :
    size ∈ (List.range n).drop 1 ↔ 0 < size ∧ size < n := by
  rw [List.range_eq_range', List.drop_range']
  simp only [Nat.mul_one, Nat.zero_add, List.mem_range'_1]
  omega

@[simp] theorem levels_length (n : ℕ) : (levels n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [levels, ih]

/-- Extending the execution history never changes an earlier stage. -/
theorem levels_preserve {n k : ℕ} (hk : k ≤ n) :
    (levels (n+1))[k]? = (levels n)[k]? := by
  rw [levels]
  apply List.getElem?_append_left
  rw [levels_length]
  omega

theorem levels_stable {n k : ℕ} (hk : k ≤ n) :
    (levels n)[k]? = (levels k)[k]? := by
  induction n with
  | zero =>
    have : k=0 := by omega
    subst k
    rfl
  | succ n ih =>
    by_cases h : k ≤ n
    · rw [levels_preserve h, ih h]
    · have : k=n+1 := by omega
      subst k
      rfl

theorem orders_zero : orders 0 = [] := rfl

theorem orders_one : orders 1 = [[]] := rfl

theorem outputs_congr {n : ℕ} (states states' : ℕ → List Order)
    (h : ∀ k, 0<k → k<n → states k = states' k) :
    outputs states n = outputs states' n := by
  unfold outputs
  apply List.flatMap_congr
  intro size hs
  have hs' := mem_sizes.mp hs
  rw [h (n-size) (by omega) (by omega)]
  apply List.flatMap_congr
  intro outer _
  apply List.flatMap_congr
  intro cut _
  rw [h size hs'.1 hs'.2]

theorem orders_succ (n : ℕ) (hn : 0<n) :
    orders (n+1) = (grow orders (n+1)).toList := by
  unfold orders
  rw [levels, List.getElem?_append_right (by rw [levels_length])]
  simp only [levels_length, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
    if_neg (by omega : n≠0)]
  unfold grow
  congr 2
  apply outputs_congr
  intro k _ hk
  exact congrArg (fun x : Option (List Order) => x.getD [])
    (levels_stable (show k ≤ n by omega))

/-- The least recursive family from singletons under exactly the script's gap,
bridge, orientation and literal-normalization choices. -/
inductive Reachable : ℕ → Order → Prop
  | singleton : Reachable 1 []
  | join {n size outer inside cut} (hsize : 0<size) (hlt : size<n)
      (hout : Reachable (n-size) outer) (hin : Reachable size inside)
      (hcut : cut ∈ cuts outer size) (flipped : Bool) :
      Reachable n (join outer inside size cut flipped)

theorem orders_sound {n : ℕ} {e : Order} (he : e ∈ orders n) : Reachable n e := by
  induction n using Nat.strong_induction_on generalizing e with
  | h n ih =>
    cases n with
    | zero => simpa [orders_zero] using he
    | succ n =>
      by_cases hn : n=0
      · subst n
        have he' : e=[] := by simpa [orders_one] using he
        subst e
        exact .singleton
      · rw [orders_succ n (by omega), mem_grow, mem_outputs] at he
        obtain ⟨size,hs,outer,hout,cut,hcut,inside,hin,he⟩ := he
        have hb := mem_sizes.mp hs
        have ho := ih (n+1-size) (by omega) hout
        have hi := ih size hb.2 hin
        rcases he with rfl | rfl
        · exact .join hb.1 hb.2 ho hi hcut false
        · exact .join hb.1 hb.2 ho hi hcut true

theorem orders_complete {n : ℕ} {e : Order} (he : Reachable n e) : e ∈ orders n := by
  induction he with
  | singleton => simp [orders_one]
  | @join n size outer inside cut hsize hlt hout hin hcut flipped ihout ihin =>
    cases n with
    | zero => omega
    | succ n =>
      rw [orders_succ n (by omega), mem_grow, mem_outputs]
      refine ⟨size,mem_sizes.mpr ⟨hsize,hlt⟩,outer,ihout,cut,hcut,inside,ihin,?_⟩
      cases flipped <;> simp

/-- Exact equivalence to the recursive procedure, in both directions. -/
theorem mem_orders_iff (n : ℕ) (e : Order) : e ∈ orders n ↔ Reachable n e :=
  ⟨orders_sound, orders_complete⟩

end ExactPath.IntervalExperiment
