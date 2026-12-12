import ExactPath.ValleyTransferScaling

/-! Deleting arm positions preserves the exact real valley condition. -/
namespace ExactPath

def RealValleyList : List ℝ → Prop
  | [] => True
  | h::hs => RealValleyWidths h hs

 theorem RealValleyWidths.split_descending_rising {h : ℝ} {hs : List ℝ}
    (hv : RealValleyWidths h hs) :
    ∃ a b : List ℝ,h::hs=a++b ∧ a.Pairwise (·≥·) ∧ b.Pairwise (·≤·) := by
  induction hv with
  | rising h hs hm => exact ⟨[],h::hs,rfl,by simp,hm⟩
  | @descending h k ks hk hv ih =>
    obtain ⟨a,b,he,ha,hb⟩ := ih
    cases a with
    | nil =>
      simp only [List.nil_append] at he
      exact ⟨[h],b,by simp [he],by simp,hb⟩
    | cons x xs =>
      simp only [List.cons_append,List.cons.injEq] at he
      rcases he with ⟨rfl,he⟩
      refine ⟨h::k::xs,b,by simp [he],?_,hb⟩
      apply List.pairwise_cons.mpr
      refine ⟨?_,ha⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact hk
      · exact ((List.pairwise_cons.mp ha).1 y hy).trans hk

 theorem RealValleyList.of_split (a b : List ℝ)
    (ha : a.Pairwise (·≥·)) (hb : b.Pairwise (·≤·)) : RealValleyList (a++b) := by
  induction a with
  | nil =>
    cases b with
    | nil => trivial
    | cons h hs => exact .rising h hs hb
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases b with
      | nil => exact .rising x [] (by simp)
      | cons y ys =>
        by_cases hxy : x≤y
        · apply RealValleyWidths.rising
          apply List.pairwise_cons.mpr
          refine ⟨?_,hb⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl|hz
          · exact hxy
          · exact hxy.trans ((List.pairwise_cons.mp hb).1 z hz)
        · exact .descending (le_of_not_ge hxy) (.rising y ys hb)
    | cons y ys =>
      exact .descending ((List.pairwise_cons.mp ha).1 y (by simp))
        (ih (List.pairwise_cons.mp ha).2)

 theorem RealValleyList.sublist {a b : List ℝ} (hv : RealValleyList b)
    (hab : a.Sublist b) : RealValleyList a := by
  cases b with
  | nil => have : a=[] := List.sublist_nil.mp hab; simp [this,RealValleyList]
  | cons h hs =>
    obtain ⟨l,r,he,hl,hr⟩ := hv.split_descending_rising
    rw [he] at hab
    obtain ⟨a₁,a₂,haa,ha₁,ha₂⟩ := List.sublist_append_iff.mp hab
    rw [haa]
    exact RealValleyList.of_split a₁ a₂ (hl.sublist ha₁) (hr.sublist ha₂)

 theorem RealValleyWidths.map_monotone {h : ℝ} {hs : List ℝ}
    (hv : RealValleyWidths h hs) (f : ℝ → ℝ) (hf : Monotone f) :
    RealValleyWidths (f h) (hs.map f) := by
  induction hv with
  | rising h hs hm =>
    apply RealValleyWidths.rising
    exact List.pairwise_map.mpr (hm.imp (fun h=>hf h))
  | descending hk hv ih => exact .descending (hf hk) ih

 theorem RealValleyList.map_monotone {l : List ℝ} (hv : RealValleyList l)
    (f : ℝ → ℝ) (hf : Monotone f) : RealValleyList (l.map f) := by
  cases l with
  | nil => trivial
  | cons h hs => exact RealValleyWidths.map_monotone hv f hf

 theorem RealValleyList.divide {l : List ℝ} (hv : RealValleyList l)
    (S : ℝ) (hS : 0≤S) : RealValleyList (l.map (fun a=>a/S)) :=
  hv.map_monotone _ (fun _ _ hab=>div_le_div_of_nonneg_right hab hS)

end ExactPath
