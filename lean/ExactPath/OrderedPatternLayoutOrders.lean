import ExactPath.OrderedPatternMargins
import Mathlib.Data.Finset.Sort

/-! Rank-sorted literal source lists satisfy the finite insertion tests. -/
namespace ExactPath.OrderedBranchPacketData
open scoped BigOperators
attribute [local instance] Classical.propDecidable

noncomputable def rankEarlier (F : OrderedBranchPacketData) [Fintype F.E]
    (rank : F.E → ℕ) (side : F.E → Bool) (e : F.E) : Finset F.E :=
  Finset.univ.filter (fun f => side f=side e ∧ rank f<rank e ∧ ¬F.Ancestor f e)

 theorem mem_rankEarlier (F : OrderedBranchPacketData) [Fintype F.E]
    (rank : F.E → ℕ) (side : F.E → Bool) (f e : F.E) :
    f∈F.rankEarlier rank side e ↔ side f=side e ∧ rank f<rank e ∧ ¬F.Ancestor f e := by
  classical
  simp [rankEarlier]

 theorem load_le_rankEarlier (F : OrderedBranchPacketData) [Fintype F.E]
    (rank : F.E → ℕ) (side : F.E → Bool) (w : F.E → ℕ)
    (past : List F.E) (hn : past.Nodup) (e : F.E)
    (hs : ∀f∈past,side f=side e) (hr : ∀f∈past,rank f<rank e) :
    F.nonancestorLoad w past (some e) ≤ ∑f∈F.rankEarlier rank side e,w f := by
  classical
  unfold nonancestorLoad
  rw [← List.sum_toFinset w (hn.filter _)]
  apply Finset.sum_le_sum_of_subset
  intro f hf
  obtain ⟨hmem,hnot⟩ := List.mem_filter.mp (List.mem_toFinset.mp hf)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs f hmem,hr f hmem,by simpa [TipAncestor] using hnot⟩

 theorem sideTests_rank_aux (F : OrderedBranchPacketData) [Fintype F.E]
    (rank : F.E → ℕ) (side : F.E → Bool) (w : F.E → ℕ)
    (hp : ∀ e p,F.parent e=some p → rank p<rank e ∧ side p=side e)
    (hw : ∀e,(∑f∈F.rankEarlier rank side e,w f)<w e)
    (b : Bool) (todo past : List F.E)
    (ht : todo.Pairwise (fun e f=>rank e<rank f)) (hn : past.Nodup)
    (hs : ∀e∈past++todo,side e=b)
    (hc : ∀e,side e=b → e∈past++todo)
    (hb : ∀e∈past,∀f∈todo,rank e<rank f) : F.SideTests w past todo := by
  classical
  induction todo generalizing past with
  | nil => trivial
  | cons e es ih =>
    obtain ⟨he,ht⟩ := List.pairwise_cons.mp ht
    have hse : side e=b := hs e (by simp)
    have hep : e∉past := by intro h; have := hb e h e (by simp); omega
    refine ⟨?_,lt_of_le_of_lt (F.load_le_rankEarlier rank side w past hn e ?_ ?_) (hw e),?_⟩
    · cases hpar : F.parent e with
      | none => exact Or.inl rfl
      | some p =>
        obtain ⟨hpr,hps⟩ := hp e p hpar
        have hpm := hc p (hps.trans hse)
        rcases List.mem_append.mp hpm with hpm | hpm
        · exact Or.inr ⟨p,hpm,rfl⟩
        · rcases List.mem_cons.mp hpm with hpm | hpm
          · subst p; omega
          · have := he p hpm; omega
    · intro f hf; exact (hs f (List.mem_append.mpr (Or.inl hf))).trans hse.symm
    · intro f hf; exact hb f hf e (by simp)
    · apply ih (e::past) ht (List.nodup_cons.mpr ⟨hep,hn⟩)
      · intro f hf
        apply hs f
        simp only [List.mem_append,List.mem_cons] at hf ⊢
        tauto
      · intro f hf
        have hm := hc f hf
        simp only [List.mem_append,List.mem_cons] at hm ⊢
        tauto
      · intro f hf g hg
        rcases List.mem_cons.mp hf with rfl | hf
        · exact he g hg
        · exact hb f hf g (by simp [hg])

 theorem sideTests_rank (F : OrderedBranchPacketData) [Fintype F.E]
    (rank : F.E → ℕ) (side : F.E → Bool) (w : F.E → ℕ)
    (hp : ∀ e p,F.parent e=some p → rank p<rank e ∧ side p=side e)
    (hw : ∀e,(∑f∈F.rankEarlier rank side e,w f)<w e)
    (b : Bool) (l : List F.E)
    (hl : l.Pairwise (fun e f=>rank e<rank f))
    (hc : ∀e,e∈l ↔ side e=b) : F.SideTests w [] l :=
  F.sideTests_rank_aux rank side w hp hw b l [] hl (by simp)
    (by simpa using fun e he=>(hc e).mp he)
    (by simpa using fun e he=>(hc e).mpr he) (by simp)

/-- The central edge may be selected before any widths: take a globally first
edge in the actual rank order. The remaining two side lists are constructed. -/
theorem rank_orders (F : OrderedBranchPacketData) [Fintype F.E]
    (rank : F.E → ℕ) (hrank : Function.Injective rank) (side : F.E → Bool)
    (w : F.E → ℕ)
    (hp : ∀ e p,F.parent e=some p → rank p<rank e ∧ side p=side e)
    (hw : ∀e,(∑f∈F.rankEarlier rank side e,w f)<w e)
    (c : F.E) (hc : ∀e,rank c≤rank e) :
    F.parent c=none ∧ ∃ right left : List F.E,
      (c::(right++left)).Nodup ∧ (∀e,e=c ∨ e∈right ∨ e∈left) ∧
      F.SideTests w [c] right ∧ F.SideTests w [] left := by
  classical
  letI : LinearOrder F.E := LinearOrder.lift' rank hrank
  let R := Finset.univ.filter (fun e => e≠c ∧ side e=side c)
  let L := Finset.univ.filter (fun e => side e≠side c)
  let right := R.sort (·≤·)
  let left := L.sort (·≤·)
  have memR (e) : e∈right ↔ e≠c ∧ side e=side c := by simp [right,R]
  have memL (e) : e∈left ↔ side e≠side c := by simp [left,L]
  have ordR : right.Pairwise (fun e f => rank e<rank f) := R.sortedLT_sort.pairwise
  have ordL : left.Pairwise (fun e f => rank e<rank f) := L.sortedLT_sort.pairwise
  have ordCR : (c::right).Pairwise (fun e f => rank e<rank f) := by
    apply List.pairwise_cons.mpr ⟨?_,ordR⟩
    intro e he
    have hne := (memR e).mp he
    exact lt_of_le_of_ne (hc e) (fun h=>hne.1 (hrank h.symm))
  have testsR : F.SideTests w [] (c::right) := by
    apply F.sideTests_rank rank side w hp hw (side c) _ ordCR
    intro e
    simp only [List.mem_cons,memR]
    constructor
    · rintro (rfl | ⟨_,h⟩) <;> simp_all
    · intro h
      by_cases he : e=c
      · exact Or.inl he
      · exact Or.inr ⟨he,h⟩
  have testsL : F.SideTests w [] left := by
    apply F.sideTests_rank rank side w hp hw (!(side c)) _ ordL
    intro e
    rw [memL]
    cases side e <;> cases side c <;> decide
  have hnR : right.Nodup := Finset.sort_nodup _ _
  have hnL : left.Nodup := Finset.sort_nodup _ _
  refine ⟨?_,right,left,?_,?_,testsR.2.2,testsL⟩
  · cases h : F.parent c with
    | none => rfl
    | some p => have hlt := (hp c p h).1; have hle := hc p; omega
  · apply List.nodup_cons.mpr
    refine ⟨?_,List.nodup_append.mpr ⟨hnR,hnL,?_⟩⟩
    · simp [List.mem_append,memR,memL]
    · intro e he f hf hef
      subst f
      exact ((memL e).mp hf) ((memR e).mp he).2
  · intro e
    by_cases he : e=c
    · exact Or.inl he
    · by_cases hs : side e=side c
      · exact Or.inr (Or.inl ((memR e).mpr ⟨he,hs⟩))
      · exact Or.inr (Or.inr ((memL e).mpr hs))

end ExactPath.OrderedBranchPacketData
