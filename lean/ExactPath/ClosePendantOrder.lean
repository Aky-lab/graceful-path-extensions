import ExactPath.DiscrepancyPortPermutation

/-! Root-excluded discrepancy bounds for simultaneous pendant insertion. The
original core is not one of the balanced pieces and has no order bound. -/
namespace ExactPath.ClosePendant
open Discrepancy

/-- No distinguished item is charged to either discrepancy budget. -/
theorem undistinguished_width_bounds {α : Type*} (w : α → ℝ)
    (ps : List (α × α)) (r : List α) (μ D : ℝ) (hD : 0 ≤ D)
    (hw : ∀ x ∈ flattenPairs ps ++ r, |w x-μ| ≤ D)
    (hr : r.length ≤ 1)
    (hp : ∀ j, |prefixSum (pairSum (fun x => w x-μ)) ps j| ≤ D)
    (ht : (ps.map (pairSum (fun x => w x-μ))).sum = 0) :
    (∀ j, |prefixSum (fun x => w x-μ) (flattenPairs ps ++ r) j| ≤ 2*D) ∧
    |((flattenPairs ps ++ r).map (fun x => w x-μ)).sum| ≤ D := by
  let f := fun x => w x-μ
  have htotal : ((flattenPairs ps).map f).sum=0 := by rw [sum_flattenPairs]; exact ht
  have hprefix : ∀ j, |prefixSum f (flattenPairs ps) j| ≤ 2*D := by
    have hh := flattenPairs_prefix_bound f ps 0 D D hD
      (fun p hp => hw p.1 (List.mem_append_left _ (pair_entries_mem hp).1))
      (by simpa using hp)
    simpa only [zero_add,show D+D=2*D by ring] using hh
  have hsuffix : ∀ j, |prefixSum f r j| ≤ D := by
    intro j
    apply short_sum_bound f (r.take j) D hD
    · rw [List.length_take]; exact (min_le_right _ _).trans hr
    · intro x hx; exact hw x (List.mem_append_right _ (List.mem_of_mem_take hx))
  constructor
  · have hh := prefix_bound_append f (flattenPairs ps) r 0 (2*D)
      (by simpa using hprefix)
      (by intro j; simpa [htotal] using (hsuffix j).trans (by linarith : D≤2*D))
    exact fun j => by simpa only [zero_add] using hh j
  · change |((flattenPairs ps++r).map f).sum|≤D
    simp only [List.map_append,List.sum_append,htotal,zero_add]
    exact short_sum_bound f r D hD hr (fun x hx => hw x (List.mem_append_right _ hx))

/-- Signed errors of the path pieces, starting with the far-side orientation. -/
def pairErrors {α : Type*} (g : α → ℝ) (ps : List (α × α)) (r : List α) : List ℝ :=
  flattenPairs (errorPairs g ps) ++ r.map (fun x => -g x)

theorem pairErrors_bound {α : Type*} (g : α → ℝ)
    (ps : List (α × α)) (r : List α) (c : ℝ) (hc : 0≤c)
    (hg : ∀ x ∈ flattenPairs ps ++ r, |g x|≤c/2) (hr : r.length≤1)
    (hp : ∀ j, |prefixSum (fun p => g p.2-g p.1) ps j|≤c) :
    ∀ j, |prefixSum id (pairErrors g ps r) j|≤3*c/2 := by
  have hpre : ∀ j, |prefixSum id (flattenPairs (errorPairs g ps)) j|≤3*c/2 := by
    have hh := flattenPairs_prefix_bound id (errorPairs g ps) 0 c (c/2) (by linarith)
      (by
        intro p hp
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        simpa using hg q.1 (List.mem_append_left _ (pair_entries_mem hq).1))
      (by simpa using hp)
    simpa only [zero_add,show c+c/2=3*c/2 by ring] using hh
  have htotal : |((flattenPairs (errorPairs g ps)).map id).sum|≤c := by
    rw [sum_flattenPairs]
    have hh := hp ps.length
    rw [← errorPairs_prefix] at hh
    simpa [errorPairs] using hh
  have hshort : ∀ j, |prefixSum id (r.map (fun x => -g x)) j|≤c/2 := by
    intro j
    rw [prefixSum_map]
    apply short_sum_bound _ (r.take j) (c/2) (by linarith)
    · rw [List.length_take]; exact (min_le_right _ _).trans hr
    · intro x hx; simpa using hg x (List.mem_append_right _ (List.mem_of_mem_take hx))
  have hh := prefix_bound_append id (flattenPairs (errorPairs g ps))
    (r.map (fun x => -g x)) 0 (3*c/2) (by simpa using hpre)
    (by
      intro j
      simp only [zero_add]
      exact (abs_add_le _ _).trans (by linarith [htotal,hshort j]))
  simpa only [zero_add,pairErrors] using hh

/-- Every list admits a genuine identity-preserving ordering with small width
and class discrepancy. Neither the order nor endpoint labelings are assumed. -/
theorem exists_pendant_order {α : Type*} (w g : α → ℝ) (l : List α)
    (lo hi c : ℝ) (hinterval : lo≤hi) (hc : 0≤c)
    (hlo : ∀ x∈l,lo≤w x) (hhi : ∀ x∈l,w x≤hi)
    (hg : ∀ x∈l,|g x|≤c/2) :
    ∃ μ : ℝ, ∃ ps : List (α × α), ∃ r : List α,
      lo≤μ ∧ μ≤hi ∧ (flattenPairs ps++r).Perm l ∧ r.length≤1 ∧
      (∀ j,|prefixSum (fun x => w x-μ) (flattenPairs ps++r) j|≤2*(hi-lo)) ∧
      |((flattenPairs ps++r).map (fun x => w x-μ)).sum|≤hi-lo ∧
      (∀ j,|prefixSum id (pairErrors g ps r) j|≤3*c/2) := by
  obtain ⟨μ,ps,r,hμlo,hμhi,hperm,hr,hw,ht⟩ :=
    exists_width_balanced_pairs w l lo hi hinterval hlo hhi
  obtain ⟨qs,hq,hqw,hqt,hqe⟩ := orient_width_balanced_pairs w g ps μ (hi-lo) c hc
    (fun x hx => hg x (hperm.mem_iff.mp (List.mem_append_left _ hx))) hw ht
  have hperm' := (hq.append_right r).trans hperm
  have hw' : ∀ x∈flattenPairs qs++r,|w x-μ|≤hi-lo := by
    intro x hx
    have hx' := hperm'.mem_iff.mp hx
    exact abs_sub_le_width (hlo x hx') (hhi x hx') hμlo hμhi
  have hb := undistinguished_width_bounds w qs r μ (hi-lo) (by linarith) hw' hr hqw hqt
  exact ⟨μ,qs,r,hμlo,hμhi,hperm',hr,hb.1,hb.2,
    pairErrors_bound g qs r c hc (fun x hx => hg x (hperm'.mem_iff.mp hx)) hr hqe⟩

/-- Exact signed list, with the first path far from its parent. -/
def signedPaths {α : Type*} (g : α → ℝ) (ps : List (α × α)) (r : List α) :
    List (α × ℝ) :=
  flattenPairs (ps.map (fun p => ((p.1,-g p.1),(p.2,g p.2)))) ++
    r.map (fun x => (x,-g x))

@[simp] theorem signedPaths_ids {α : Type*} (g : α → ℝ)
    (ps : List (α × α)) (r : List α) :
    (signedPaths g ps r).map Prod.fst=flattenPairs ps++r := by
  induction ps with
  | nil => simp [signedPaths,flattenPairs,List.map_map,Function.comp_def]
  | cons p ps ih => simpa [signedPaths,flattenPairs] using ih

@[simp] theorem signedPaths_errors {α : Type*} (g : α → ℝ)
    (ps : List (α × α)) (r : List α) :
    (signedPaths g ps r).map Prod.snd=pairErrors g ps r := by
  induction ps with
  | nil => simp [signedPaths,pairErrors,flattenPairs,errorPairs,List.map_map]
  | cons p ps ih => simpa [signedPaths,pairErrors,flattenPairs,errorPairs] using ih

/-- Finite, indexed version with an actual permutation of the named paths. -/
theorem exists_indexed_pendant_order {h : ℕ} (w g : Fin h → ℝ)
    (lo hi c : ℝ) (hinterval : lo≤hi) (hc : 0≤c)
    (hlo : ∀ i,lo≤w i) (hhi : ∀ i,w i≤hi) (hg : ∀ i,|g i|≤c/2) :
    ∃ μ : ℝ, ∃ e : Equiv.Perm (Fin h),
      (∀ j,j≤h → |prefixSum (fun i => w (e i)-μ) (List.ofFn id) j|≤2*(hi-lo)) ∧
      |((List.ofFn id).map (fun i => w (e i)-μ)).sum|≤hi-lo ∧
      (∀ j,|prefixSum (fun i : Fin h => if i.val%2=0 then -g (e i) else g (e i))
        (List.ofFn id) j|≤3*c/2) := by
  classical
  obtain ⟨μ,ps,r,hμlo,hμhi,hperm,hr,hw,ht,he⟩ := exists_pendant_order w g
    (List.ofFn id) lo hi c hinterval hc (fun x _ => hlo x) (fun x _ => hhi x)
    (fun x _ => hg x)
  let q := signedPaths g ps r
  have hids : q.map Prod.fst=flattenPairs ps++r := signedPaths_ids g ps r
  have hlen : q.length=h := by
    have hh := hperm.length_eq
    rw [← hids,List.length_map,List.length_ofFn] at hh
    exact hh
  have hn : (q.map Prod.fst).Nodup := by
    rw [hids]
    exact hperm.nodup_iff.mpr (List.nodup_ofFn.mpr Function.injective_id)
  have hall : ∀ x : Fin h,x∈q.map Prod.fst := by
    intro x
    rw [hids]
    exact hperm.mem_iff.mpr (List.mem_ofFn.mpr ⟨x,rfl⟩)
  let e : Equiv.Perm (Fin h) := (finCongr hlen.symm).trans (depthPieceEquiv q hn hall)
  have hid (i : Fin h) : e i=(q.get (Fin.cast hlen.symm i)).1 :=
    depthPieceEquiv_apply q hn hall _
  have hlist : List.ofFn (fun i : Fin h => q.get (Fin.cast hlen.symm i))=q := by
    rw [Discrepancy.ofFn_cast,List.ofFn_get]
  have hwmap : (List.ofFn id).map (fun i : Fin h => w (e i)-μ)=
      (flattenPairs ps++r).map (fun x => w x-μ) := by
    rw [← hids,List.map_map]
    conv_rhs => rw [← hlist]
    simp only [List.map_ofFn,Function.comp_def,id_eq,hid]
  have hemap : (List.ofFn id).map (fun i : Fin h =>
      if i.val%2=0 then -g (e i) else g (e i))=pairErrors g ps r := by
    rw [← signedPaths_errors]
    change _=q.map Prod.snd
    conv_rhs => rw [← hlist]
    simp only [List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    have hk : i.val<(flattenPairs ps++r).length := by
      rw [← hids,List.length_map,hlen]
      exact i.isLt
    obtain ⟨hq,herr⟩ := signedPairs_get_error g ps r hr i.val hk
    simp only [Function.comp_def,id_eq]
    rw [hid]
    exact herr.symm
  refine ⟨μ,e,?_,?_,?_⟩
  · intro j _
    rw [prefixSum_eq_of_map_eq _ _ hwmap]
    exact hw j
  · rw [hwmap]; exact ht
  · intro j
    rw [prefixSum_eq_of_map_eq _ id (by simpa using hemap)]
    exact he j
end ExactPath.ClosePendant
