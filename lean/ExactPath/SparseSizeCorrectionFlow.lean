import ExactPath.SparseSizeCorrectionGraph

namespace ExactPath.SparseSizeCorrection
open scoped BigOperators

variable {V : Type*} [DecidableEq V] {T : SimpleGraph V}

/-- Signed edge usage of a literal walk. -/
def route {u v : V} (p : T.Walk u v) (a b : V) : ℤ :=
  ((p.darts.map (·.toProd)).count (a,b) : ℤ) -
  ((p.darts.map (·.toProd)).count (b,a) : ℤ)

@[simp] theorem route_nil (u a b : V) : route (SimpleGraph.Walk.nil : T.Walk u u) a b=0 := by
  simp [route]

theorem route_cons {u v w : V} (h : T.Adj u v) (p : T.Walk v w) (a b : V) :
    route (p.cons h) a b = route p a b +
      (if u=a ∧ v=b then 1 else 0) - (if u=b ∧ v=a then 1 else 0) := by
  simp only [route,SimpleGraph.Walk.darts_cons,List.map_cons,List.count_cons,
    SimpleGraph.Dart.toProd,Prod.mk.injEq,beq_iff_eq,Nat.cast_add]
  split_ifs <;> simp only [Nat.cast_one,Nat.cast_zero] <;> ring

theorem route_abs_le_one {u v : V} (p : T.Walk u v) (hp : p.IsPath) (a b : V) :
    |route p a b|≤1 := by
  have hn : (p.darts.map (·.toProd)).Nodup := by
    apply List.Nodup.of_map (fun z : V×V => s(z.1,z.2))
    simpa only [List.map_map,Function.comp_def] using hp.isTrail.edges_nodup
  have h1 := List.nodup_iff_count_le_one.mp hn (a,b)
  have h2 := List.nodup_iff_count_le_one.mp hn (b,a)
  unfold route
  rw [abs_le]
  constructor <;> omega

theorem route_zero_of_not_adj {u v : V} (p : T.Walk u v) (a b : V)
    (h : ¬T.Adj a b) : route p a b=0 := by
  induction p with
  | nil => simp
  | @cons x y z hxy p ih =>
    rw [route_cons,ih]
    have h1 : ¬(x=a ∧ y=b) := by rintro ⟨rfl,rfl⟩; exact h hxy
    have h2 : ¬(x=b ∧ y=a) := by rintro ⟨rfl,rfl⟩; exact h hxy.symm
    simp [h1,h2]

theorem route_antisymm {u v : V} (p : T.Walk u v) (a b : V) :
    route p a b = -route p b a := by unfold route; ring

/-- Divergence of a walk is exactly its two endpoints. -/
theorem route_divergence [Fintype V] {u v : V} (p : T.Walk u v) (a : V) :
    ∑ b, route p a b = (if u=a then 1 else 0)-(if v=a then 1 else 0) := by
  induction p with
  | nil => simp
  | @cons x y z hxy p ih =>
    simp only [route_cons,Finset.sum_sub_distrib,Finset.sum_add_distrib,ih]
    have hx : (∑ b : V, if x=a ∧ y=b then (1:ℤ) else 0) = if x=a then 1 else 0 := by
      by_cases h : x=a <;> simp [h]
    have hy : (∑ b : V, if x=b ∧ y=a then (1:ℤ) else 0) = if y=a then 1 else 0 := by
      by_cases h : y=a <;> simp [h]
    rw [hx,hy]
    ring

/-- A connected graph carries every zero-sum integer demand with edge capacity
bounded by the demand's ℓ1 norm. No flow is supplied as a hypothesis. -/
theorem exists_bounded_flow [Fintype V] (hT : T.Connected) (d : V → ℤ)
    (hd : ∑ a, d a=0) :
    ∃ f : V → V → ℤ,
      (∀ a b, f a b = -f b a) ∧
      (∀ a b, ¬T.Adj a b → f a b=0) ∧
      (∀ a, ∑ b, f a b=d a) ∧
      (∀ a b, |f a b|≤∑ g, |d g|) := by
  classical
  let root : V := Classical.choice hT.nonempty
  choose p hp using (fun g => (hT.preconnected g root).exists_isPath)
  let f := fun a b => ∑ g, d g * route (p g) a b
  refine ⟨f,?_,?_,?_,?_⟩
  · intro a b
    dsimp [f]
    simp only [route_antisymm (p _) a b,mul_neg,Finset.sum_neg_distrib]
  · intro a b hab
    simp [f,route_zero_of_not_adj _ _ _ hab]
  · intro a
    dsimp [f]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,route_divergence,mul_sub,Finset.sum_sub_distrib]
    have hh : (∑ g, d g*(if g=a then 1 else 0)) = d a := by simp
    rw [hh]
    rw [← Finset.sum_mul,hd]
    simp
  · intro a b
    dsimp [f]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro g hg
    rw [abs_mul]
    have hh := route_abs_le_one (p g) (hp g) a b
    nlinarith [abs_nonneg (d g)]

/-- A genuinely sparse boundary selection and its bounded, exact integer flow,
constructed together from the literal group sequence. -/
theorem exists_sparse_routing [Fintype V] (name : ℕ → V) (q : ℕ)
    (covers : ∀ g, ∃ k ≤ q, name k=g) (d : V → ℤ) (hd : ∑ g, d g=0) :
    ∃ (T : SimpleGraph V) (boundary : T.edgeSet → ℕ) (f : V → V → ℤ)
      (S : Finset ℕ),
      T.IsTree ∧ Function.Injective boundary ∧
      (∀ e, boundary e<q ∧ s(name (boundary e),name (boundary e+1))=e.val) ∧
      (∀ k, k ∈ S ↔ ∃ e, boundary e=k) ∧ S.card+1=Fintype.card V ∧
      (∀ a b, f a b = -f b a) ∧
      (∀ a b, ¬T.Adj a b → f a b=0) ∧
      (∀ a, ∑ b, f a b=d a) ∧
      (∀ a b, |f a b|≤∑ g, |d g|) := by
  classical
  obtain ⟨T,b,hT,hi,hb,S,hS,hcard⟩ := exists_selected_boundaries name q covers
  obtain ⟨f,hanti,hsupp,hdiv,hcap⟩ := exists_bounded_flow hT.connected d hd
  exact ⟨T,b,f,S,hT,hi,hb,hS,hcard,hanti,hsupp,hdiv,hcap⟩

end ExactPath.SparseSizeCorrection
