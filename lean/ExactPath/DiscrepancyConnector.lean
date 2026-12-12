import ExactPath.DiscrepancyBoundary

/-! Complete U6 discrepancy package. Its existence theorem constructs both
orders from finite input data; it does not accept a balanced-order provider. -/
namespace ExactPath.Discrepancy

/-- Attach the signed physical left-block error to each ordered piece. -/
def signedPieces {α : Type*} (a : α) (e₀ : ℝ) (g : α → ℝ)
    (ps : List (α × α)) (r : List α) : List (α × ℝ) :=
  (a,e₀) :: (flattenPairs (ps.map (fun p => ((p.1,-g p.1),(p.2,g p.2)))) ++
    r.map (fun b => (b,-g b)))

@[simp] theorem signedPieces_ids {α : Type*} (a : α) (e₀ : ℝ) (g : α → ℝ)
    (ps : List (α × α)) (r : List α) :
    (signedPieces a e₀ g ps r).map Prod.fst = a :: (flattenPairs ps ++ r) := by
  have hp : (flattenPairs (ps.map (fun p => ((p.1,-g p.1),(p.2,g p.2))))).map Prod.fst =
      flattenPairs ps := by
    induction ps with
    | nil => rfl
    | cons p ps ih => simp only [List.map_cons,flattenPairs_cons,ih]
  simp [signedPieces,hp,List.map_map,Function.comp_def]

@[simp] theorem signedPieces_errors {α : Type*} (a : α) (e₀ : ℝ) (g : α → ℝ)
    (ps : List (α × α)) (r : List α) :
    (signedPieces a e₀ g ps r).map Prod.snd = leftErrors e₀ g ps r := by
  have hp : (flattenPairs (ps.map (fun p => ((p.1,-g p.1),(p.2,g p.2))))).map Prod.snd =
      flattenPairs (errorPairs g ps) := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simpa only [List.map_cons,flattenPairs_cons,errorPairs] using
        congrArg (fun l => -g p.1 :: g p.2 :: l) ih
  simp [signedPieces,leftErrors,hp,List.map_map,Function.comp_def]

/-- Assign the fixed class error with alternating depth parity. -/
def alternatingSigned {α : Type*} (g : α → ℝ) : Bool → List α → List (α × ℝ)
  | _, [] => []
  | neg, b :: bs => (b, if neg then -g b else g b) :: alternatingSigned g (!neg) bs

/-- The constructed errors are exactly the prescribed errors with depth
parity, not arbitrary replacement errors chosen only to satisfy a bound. -/
theorem signedPieces_eq_alternating {α : Type*} (a : α) (e₀ : ℝ) (g : α → ℝ)
    (ps : List (α × α)) (r : List α) (hr : r.length ≤ 1) :
    signedPieces a e₀ g ps r = (a,e₀) :: alternatingSigned g true (flattenPairs ps ++ r) := by
  have htail : flattenPairs (ps.map (fun p => ((p.1,-g p.1),(p.2,g p.2)))) ++
      r.map (fun b => (b,-g b)) = alternatingSigned g true (flattenPairs ps ++ r) := by
    induction ps with
    | nil =>
      cases r with
      | nil => rfl
      | cons b r =>
        have heq : r = [] := by simpa using hr
        subst r
        rfl
    | cons p ps ih =>
      simpa only [List.map_cons,flattenPairs_cons,List.cons_append,alternatingSigned,
        Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true] using
        congrArg (fun l => (p.1,-g p.1) :: (p.2,g p.2) :: l) ih
  exact congrArg (List.cons (a,e₀)) htail

@[simp] theorem length_flattenPairs {α : Type*} (ps : List (α × α)) :
    (flattenPairs ps).length = 2*ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp [ih]; omega

/-- The singleton is present exactly when the nondistinguished population
is odd. There are no discarded pieces or parity exceptions. -/
theorem singleton_parity {α : Type*} {ps : List (α × α)} {r l : List α}
    (hp : (flattenPairs ps ++ r).Perm l) (hr : r.length ≤ 1) :
    r.length = l.length % 2 := by
  have hlen := hp.length_eq
  simp only [List.length_append,length_flattenPairs] at hlen
  omega

/-- Construct a single ordering achieving both kinds of discrepancy.
`g` is fixed before ordering. The distinguished piece is always first. -/
theorem exists_simultaneous_order {α : Type*} (w g : α → ℝ) (a : α) (l : List α)
    (lo hi c e₀ : ℝ)
    (hlo : ∀ x ∈ a :: l, lo ≤ w x) (hhi : ∀ x ∈ a :: l, w x ≤ hi)
    (hc : 0 ≤ c) (he : |e₀| ≤ c) (hg : ∀ x ∈ l, |g x| ≤ c/2) :
    ∃ μ : ℝ, ∃ ps : List (α × α), ∃ r : List α,
      lo ≤ μ ∧ μ ≤ hi ∧ (flattenPairs ps ++ r).Perm l ∧ r.length = l.length % 2 ∧
      (∀ j, |prefixSum (fun x => w x-μ) (a :: (flattenPairs ps ++ r)) j| ≤ 3*(hi-lo)) ∧
      |((a :: (flattenPairs ps ++ r)).map (fun x => w x-μ)).sum| ≤ 2*(hi-lo) ∧
      (∀ j, |prefixSum id (leftErrors e₀ g ps r) j| ≤ 3*c) := by
  have hinterval : lo ≤ hi := le_trans (hlo a List.mem_cons_self) (hhi a List.mem_cons_self)
  have hD : 0 ≤ hi-lo := by linarith
  obtain ⟨μ,ps,r,hμlo,hμhi,hperm,hr,hw,ht⟩ := exists_width_balanced_pairs w l lo hi hinterval
    (fun x hx => hlo x (List.mem_cons_of_mem a hx))
    (fun x hx => hhi x (List.mem_cons_of_mem a hx))
  obtain ⟨qs,hq,hqw,hqt,hqe⟩ := orient_width_balanced_pairs w g ps μ (hi-lo) c hc
    (fun x hx => hg x (hperm.mem_iff.mp (List.mem_append_left _ hx))) hw ht
  have hperm' := (hq.append_right r).trans hperm
  have hw' : ∀ x ∈ flattenPairs qs ++ r, |w x-μ| ≤ hi-lo := by
    intro x hx
    have hx' := List.mem_cons_of_mem a (hperm'.mem_iff.mp hx)
    exact abs_sub_le_width (hlo x hx') (hhi x hx') hμlo hμhi
  have ha := abs_sub_le_width (hlo a List.mem_cons_self) (hhi a List.mem_cons_self) hμlo hμhi
  have hwb := distinguished_width_bounds w a qs r μ (hi-lo) hD ha hw' hr hqw hqt
  have heb := leftErrors_prefix_bound e₀ c g qs r hc he
    (fun x hx => hg x (hperm'.mem_iff.mp hx)) hr hqe
  exact ⟨μ,qs,r,hμlo,hμhi,hperm',singleton_parity hperm' hr,hwb.1,hwb.2,heb⟩

/-- Full finite connector discrepancy theorem. From only the width interval
and fixed per-piece class error bounds it constructs a permutation with the
source constants, and proves the vacancy mismatch for both literal physical
orders. All constants are independent of the number of pieces. -/
theorem exists_connector_order {α : Type*} (w g : α → ℝ) (a : α) (l : List α)
    (lo hi c e₀ : ℝ)
    (hlo : ∀ x ∈ a :: l, lo ≤ w x) (hhi : ∀ x ∈ a :: l, w x ≤ hi)
    (hc : 0 ≤ c) (he : |e₀| ≤ c) (hg : ∀ x ∈ l, |g x| ≤ c/2) :
    ∃ μ : ℝ, ∃ q : List (α × ℝ),
      lo ≤ μ ∧ μ ≤ hi ∧ (q.map Prod.fst).Perm (a :: l) ∧
      q.head? = some (a,e₀) ∧
      (∃ ps r, r.length ≤ 1 ∧ q = signedPieces a e₀ g ps r) ∧
      (∀ j, |prefixSum (fun p => w p.1-μ) q j| ≤ 3*(hi-lo)) ∧
      |(q.map (fun p => w p.1-μ)).sum| ≤ 2*(hi-lo) ∧
      (∀ j, |prefixSum Prod.snd q j| ≤ 3*c) ∧
      (∀ t, t ≤ q.length →
        |prefixSum id (physicalBlocks (fun p => w p.1) Prod.snd q) (2*t)-
          vacancy (fun p => w p.1) q t| ≤ boundaryAllowance (hi-lo) c ∧
        |prefixSum id (physicalBlocks (fun p => w p.1) Prod.snd q).reverse (2*t)-
          vacancy (fun p => w p.1) q t| ≤ boundaryAllowance (hi-lo) c) := by
  obtain ⟨μ,ps,r,hμlo,hμhi,hperm,hr,hw,ht,he'⟩ :=
    exists_simultaneous_order w g a l lo hi c e₀ hlo hhi hc he hg
  let q := signedPieces a e₀ g ps r
  have hids : q.map Prod.fst = a :: (flattenPairs ps ++ r) := signedPieces_ids _ _ _ _ _
  have hers : q.map Prod.snd = leftErrors e₀ g ps r := signedPieces_errors _ _ _ _ _
  have hwq : ∀ j, |prefixSum (fun p : α × ℝ => w p.1-μ) q j| ≤ 3*(hi-lo) := by
    intro j
    have hh := hw j
    rw [← hids,prefixSum_map] at hh
    exact hh
  have htq : |(q.map (fun p : α × ℝ => w p.1-μ)).sum| ≤ 2*(hi-lo) := by
    rw [← hids,List.map_map] at ht
    exact ht
  have heq : ∀ j, |prefixSum Prod.snd q j| ≤ 3*c := by
    intro j
    have hh := he' j
    rw [← hers,prefixSum_map] at hh
    exact hh
  refine ⟨μ,q,hμlo,hμhi,?_,by simp [q,signedPieces],?_,hwq,htq,heq,?_⟩
  · rw [hids]
    exact hperm.cons a
  · exact ⟨ps,r,by omega,rfl⟩
  · intro t ht'
    have hD : 0 ≤ hi-lo := by linarith
    exact physicalBlocks_vacancy_ceil_both (fun p => w p.1) Prod.snd q μ (hi-lo) c
      hD hwq htq heq t ht'

end ExactPath.Discrepancy
