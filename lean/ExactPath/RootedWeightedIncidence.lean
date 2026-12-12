import ExactPath.RootedEdgeEncoding
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace ExactPath

open scoped BigOperators

namespace RootedEdgeEncoding

universe u v
variable {V : Type u} {G : SimpleGraph V} {r : V}

/-- The two orientations of the incoming edge of a nonroot vertex. -/
def dart (E : RootedEdgeEncoding G r) (p : {v : V // v ≠ r} × Bool) : G.Dart :=
  if p.2 then ⟨(E.parent p.1.val, p.1.val), E.parent_adj p.1.property⟩
  else ⟨(p.1.val, E.parent p.1.val), (E.parent_adj p.1.property).symm⟩

theorem dart_injective (E : RootedEdgeEncoding G r) : Function.Injective E.dart := by
  rintro ⟨v, b⟩ ⟨w, c⟩ h
  cases b <;> cases c
  · have hv : v.val = w.val := congrArg (fun d : G.Dart => d.fst) h
    exact congrArg (fun z => (z, false)) (Subtype.ext hv)
  · have hv : v.val = E.parent w.val := congrArg (fun d : G.Dart => d.fst) h
    have hw : E.parent v.val = w.val := congrArg (fun d : G.Dart => d.snd) h
    have hltv := E.parent_lt v.val v.property
    have hltw := E.parent_lt w.val w.property
    rw [hw, hv] at hltv
    exact (Nat.lt_asymm hltv hltw).elim
  · have hv : E.parent v.val = w.val := congrArg (fun d : G.Dart => d.fst) h
    have hw : v.val = E.parent w.val := congrArg (fun d : G.Dart => d.snd) h
    have hltv := E.parent_lt v.val v.property
    have hltw := E.parent_lt w.val w.property
    rw [hv, hw] at hltv
    exact (Nat.lt_asymm hltv hltw).elim
  · have hv : v.val = w.val := congrArg (fun d : G.Dart => d.snd) h
    exact congrArg (fun z => (z, true)) (Subtype.ext hv)

theorem dart_surjective (E : RootedEdgeEncoding G r) : Function.Surjective E.dart := by
  intro d
  rcases (E.adj_iff d.fst d.snd).mp d.adj with ⟨hv, hp⟩ | ⟨hw, hp⟩
  · refine ⟨(⟨d.fst, hv⟩, false), SimpleGraph.Dart.ext _ _ ?_⟩
    simp [dart, hp]
  · refine ⟨(⟨d.snd, hw⟩, true), SimpleGraph.Dart.ext _ _ ?_⟩
    simp [dart, hp]

/-- Incoming edges, each with its two orientations, are exactly the graph darts. -/
noncomputable def dartEquiv (E : RootedEdgeEncoding G r) :
    ({v : V // v ≠ r} × Bool) ≃ G.Dart :=
  Equiv.ofBijective E.dart ⟨E.dart_injective, E.dart_surjective⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Endpoint weights summed over the actual rooted edges count every vertex
exactly its graph degree times. -/
theorem sum_endpoint_eq_degree_nsmul {A : Type v} [AddCommMonoid A]
    (E : RootedEdgeEncoding G r) (w : V → A) :
    (∑ v : {v : V // v ≠ r}, (w (E.parent v.val) + w v.val)) =
      ∑ x : V, G.degree x • w x := by
  classical
  calc
    _ = ∑ d : G.Dart, w d.fst := by
      have h := E.dartEquiv.sum_comp (fun d : G.Dart => w d.fst)
      simpa [Fintype.sum_prod_type, Fintype.sum_bool, dartEquiv, dart] using h
    _ = ∑ x : V, ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = x), w d.fst :=
      (Finset.sum_fiberwise Finset.univ (fun d : G.Dart => d.fst)
        (fun d : G.Dart => w d.fst)).symm
    _ = ∑ x : V, G.degree x • w x := by
      apply Finset.sum_congr rfl
      intro x _
      calc
        _ = ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = x), w x := by
          apply Finset.sum_congr rfl
          intro d hd
          rw [(Finset.mem_filter.mp hd).2]
        _ = _ := by rw [Finset.sum_const, G.dart_fst_fiber_card_eq_degree]

/-- Integer form of the exact weighted incidence identity. -/
theorem sum_endpoint_eq_degree_mul (E : RootedEdgeEncoding G r) (w : V → ℤ) :
    (∑ v : {v : V // v ≠ r}, (w (E.parent v.val) + w v.val)) =
      ∑ x : V, (G.degree x : ℤ) * w x := by
  simpa only [nsmul_eq_mul] using E.sum_endpoint_eq_degree_nsmul w

/-- Nonnegative endpoint costs are bounded by maximum degree times total weight. -/
theorem sum_endpoint_le_degree_bound (E : RootedEdgeEncoding G r)
    (w : V → ℤ) (L : ℤ) (hw : ∀ x, 0 ≤ w x)
    (hdegree : ∀ x, (G.degree x : ℤ) ≤ L) :
    (∑ v : {v : V // v ≠ r}, (w (E.parent v.val) + w v.val)) ≤
      L * ∑ x : V, w x := by
  rw [E.sum_endpoint_eq_degree_mul, Finset.mul_sum]
  exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (hdegree x) (hw x))

/-- Natural-number form of the exact weighted incidence identity. -/
theorem sum_endpoint_eq_degree_mul_nat (E : RootedEdgeEncoding G r) (w : V → ℕ) :
    (∑ v : {v : V // v ≠ r}, (w (E.parent v.val) + w v.val)) =
      ∑ x : V, G.degree x * w x := by
  simpa only [nsmul_eq_mul, Nat.cast_id] using E.sum_endpoint_eq_degree_nsmul w

/-- Natural-number endpoint costs need no separate nonnegativity hypothesis. -/
theorem sum_endpoint_le_degree_bound_nat (E : RootedEdgeEncoding G r)
    (w : V → ℕ) (L : ℕ) (hdegree : ∀ x, G.degree x ≤ L) :
    (∑ v : {v : V // v ≠ r}, (w (E.parent v.val) + w v.val)) ≤
      L * ∑ x : V, w x := by
  rw [E.sum_endpoint_eq_degree_mul_nat, Finset.mul_sum]
  exact Finset.sum_le_sum (fun x _ => Nat.mul_le_mul_right (w x) (hdegree x))

end RootedEdgeEncoding
end ExactPath
