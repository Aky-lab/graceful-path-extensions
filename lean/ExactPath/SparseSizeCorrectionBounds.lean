import ExactPath.SparseSizeCorrectionTransfer

namespace ExactPath.SparseSizeCorrection
open scoped BigOperators

/-- Literal integer changes in depth order. -/
def depthChanges (c : ℕ → ℤ) (q : ℕ) : List ℤ :=
  (List.range q).map (widthChange c)

theorem depthChanges_sum (c : ℕ → ℤ) (q : ℕ) :
    (depthChanges c q).sum = c q-c 0 := by
  unfold depthChanges
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,prefix_widthChange]

theorem depthChanges_take_sum (c : ℕ → ℤ) (q k : ℕ) :
    ((depthChanges c q).take k).sum = c (min k q)-c 0 := by
  simp only [depthChanges,← List.map_take,List.take_range]
  exact depthChanges_sum c (min k q)

/-- The vacancy formula is twice the literal suffix sum, because each piece
contributes its correction once in each band. -/
theorem literal_suffix_eq (c : ℕ → ℤ) (q k : ℕ) (hk : k≤q) :
    2*((depthChanges c q).drop k).sum = suffixChange c q k := by
  have h := List.sum_take_add_sum_drop (depthChanges c q) k
  rw [depthChanges_sum,depthChanges_take_sum,min_eq_left hk] at h
  simp only [suffixChange,prefix_widthChange]
  omega

/-- The actual physical width list consists of the depth list followed by its
reverse: both bands of each piece receive the same integer width correction. -/
def physicalChanges (c : ℕ → ℤ) (q : ℕ) : List ℤ :=
  depthChanges c q ++ (depthChanges c q).reverse

theorem physical_prefix_eq (c : ℕ → ℤ) (q j : ℕ)
    (h0 : c 0=0) (hq : c q=0) (hj : j≤2*q) :
    ((physicalChanges c q).take j).sum = blockStartChange c q j := by
  have hlen : (depthChanges c q).length=q := by simp [depthChanges]
  have ht : (depthChanges c q).sum=0 := by rw [depthChanges_sum,h0,hq]; rfl
  simp only [physicalChanges,List.take_append,List.sum_append,hlen,blockStartChange]
  by_cases h : j≤q
  · rw [if_pos h,Nat.sub_eq_zero_of_le h]
    simp only [List.take_zero,List.sum_nil,add_zero,depthChanges_take_sum,
      min_eq_left h,h0,sub_zero]
  · rw [if_neg h,List.take_of_length_le (by omega),ht,zero_add,
      List.take_reverse,List.sum_reverse,hlen]
    have hsub : q-(j-q)=2*q-j := by omega
    rw [hsub]
    have hh := List.sum_take_add_sum_drop (depthChanges c q) (2*q-j)
    rw [ht,depthChanges_take_sum,min_eq_left (by omega),h0,sub_zero] at hh
    omega

theorem changed_start_card_le (c : ℕ → ℤ) (S : Finset ℕ) (q : ℕ)
    (hc : ∀ k, c k≠0 → k∈S) :
    ((Finset.range (2*q)).filter (fun j => blockStartChange c q j≠0)).card ≤ 2*S.card := by
  apply (Finset.card_le_card ?_).trans (affectedStarts_card S q)
  intro j hj
  have h := Finset.mem_filter.mp hj
  exact blockStartChange_support c S q j hc (by have := Finset.mem_range.mp h.1; omega) h.2

theorem changed_suffix_card_le (c : ℕ → ℤ) (S : Finset ℕ) (q : ℕ)
    (hq : c q=0) (hc : ∀ k, c k≠0 → k∈S) :
    ((Finset.range q).filter (fun k => suffixChange c q k≠0)).card ≤ S.card := by
  apply Finset.card_le_card
  intro k hk
  apply hc
  intro hz
  have hh := (Finset.mem_filter.mp hk).2
  apply hh
  rw [suffixChange_eq c q k hq,hz,mul_zero]

/-- Complete quantitative sparse correction for a nonempty depth sequence of
`q+1` pieces and `m=card V` groups. Boundary and width constants are integral. -/
theorem exists_sparse_size_correction {V : Type*} [Fintype V] [DecidableEq V]
    (name : ℕ → V) (q : ℕ) (covers : ∀ g, ∃ k≤q, name k=g)
    (d : V → ℤ) (hd : ∑ g, d g=0) :
    ∃ (c : ℕ → ℤ) (S : Finset ℕ),
      S.card=Fintype.card V-1 ∧ (∀ k∈S, 0<k ∧ k≤q) ∧
      c 0=0 ∧ c (q+1)=0 ∧
      (∀ g, (∑ k∈Finset.range (q+1), if name k=g then widthChange c k else 0)=d g) ∧
      ((Finset.range (q+1)).filter (fun k => widthChange c k≠0)).card ≤ 2*(Fintype.card V-1) ∧
      (∀ k, |widthChange c k|≤2*(∑ g, |d g|)) ∧
      (∀ k, (∑ i∈Finset.range k, widthChange c i)=c k) ∧
      (∀ k, c k≠0 → k∈S) ∧ (∀ k, |c k|≤∑ g, |d g|) ∧
      ((Finset.range (2*(q+1))).filter (fun j => blockStartChange c (q+1) j≠0)).card ≤
        2*(Fintype.card V-1) ∧
      (∀ j, |blockStartChange c (q+1) j|≤∑ g, |d g|) ∧
      ((Finset.range (q+1)).filter (fun k => suffixChange c (q+1) k≠0)).card ≤ Fintype.card V-1 ∧
      (∀ k, |suffixChange c (q+1) k|≤2*(∑ g, |d g|)) := by
  classical
  obtain ⟨c,S,hcard,hproper,h0,hq,hsupp,hcap,hgroup⟩ := exists_sparse_correction name q covers d hd
  have hcard' : S.card=Fintype.card V-1 := by omega
  refine ⟨c,S,hcard',hproper,h0,hq,hgroup,?_,?_,?_,hsupp,hcap,?_,?_,?_,?_⟩
  · simpa only [hcard'] using changed_piece_card_le c S (q+1) hsupp
  · exact abs_widthChange_le c _ hcap
  · intro k; rw [prefix_widthChange,h0,sub_zero]
  · simpa only [hcard'] using changed_start_card_le c S (q+1) hsupp
  · intro j; exact blockStartChange_abs_le c (q+1) j _ hcap
  · simpa only [hcard'] using changed_suffix_card_le c S (q+1) hq hsupp
  · intro k; exact suffixChange_abs_le c (q+1) k _ hq (hcap k)

end ExactPath.SparseSizeCorrection
