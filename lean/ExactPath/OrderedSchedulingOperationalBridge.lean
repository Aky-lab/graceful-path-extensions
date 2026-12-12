import ExactPath.OrderedSchedulingOperationalCheck

/-! Mathematical correspondence for the primitive numeric program. All graph
encodings and finite-set expressions in this module occur only in proofs. -/
namespace ExactPath.OrderedPattern.Scheduling.Operational
open Finset
variable {n : ℕ}

 theorem minimumScan_le_initial (row : Vector Bool n) (D : Vector ℚ n)
    (l : List (Fin n)) (best : ℚ) : (minimumScan row D l best).value ≤ best := by
  induction l generalizing best with
  | nil => simp [minimumScan]
  | cons w ws ih =>
    simp only [minimumScan,Run.value_bind,emit_value,read,leQ,choose_value,Run.value_pure]
    apply (ih _).trans
    split_ifs <;> simp_all

 theorem minimumScan_lower (row : Vector Bool n) (D : Vector ℚ n)
    (l : List (Fin n)) (best lower : ℚ) (hb : lower≤best)
    (h : ∀ w∈l, row[w]=true → lower≤D[w]) :
    lower ≤ (minimumScan row D l best).value := by
  induction l generalizing best with
  | nil => simpa [minimumScan] using hb
  | cons w ws ih =>
    simp only [minimumScan,Run.value_bind,emit_value,read,leQ,choose_value,Run.value_pure]
    apply ih
    · split_ifs with ha hd
      · exact h w (by simp) ha
      · exact hb
      · exact hb
    · intro x hx; exact h x (by simp [hx])

 theorem minimumScan_le_entry (row : Vector Bool n) (D : Vector ℚ n)
    (l : List (Fin n)) (best : ℚ) (w : Fin n) (hw : w∈l) (hr : row[w]=true) :
    (minimumScan row D l best).value ≤ D[w] := by
  induction l generalizing best with
  | nil => simp at hw
  | cons z zs ih =>
    simp only [minimumScan,Run.value_bind,emit_value,read,leQ,choose_value,Run.value_pure]
    rcases List.mem_cons.mp hw with he | ht
    · subst z
      apply (minimumScan_le_initial row D zs _).trans
      simp only [hr,if_true]
      split_ifs with hd
      · exact le_rfl
      · exact le_of_lt (lt_of_not_ge (of_decide_eq_false (by simpa using hd)))
    · exact ih _ ht

 theorem effectiveCell_le (vertices : List (Fin n)) (complete : ∀ v, v∈vertices)
    (A : BoolMatrix n) (D : Vector ℚ n) (v w : Fin n) (h : A[v][w]=true) :
    (effectiveCell vertices A D v).value ≤ D[w] := by
  exact minimumScan_le_entry A[v] D vertices D[v] w (complete w) h

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {r : Fin n}
  (E : RootedEdgeEncoding G r)

 theorem operational_deadline_jobs (hG : G.IsTree) (A : BoolMatrix n)
    (hA : ∀ a v, A[a][v]=ancestryBool G r hG a v)
    (P : Vector ℚ n) (p : G.edgeSet → ℚ)
    (hP : ∀ v, P[v]=DeadlinePreparation.vertexLength E p v)
    (side : G.edgeSet → Bool) (hs : RootSides G r side) (eta : ℚ)
    (b : Bool) (x : Job G side b) :
    (deadlines (List.finRange n) A P r eta).value[(child E x.edge).val] =
      @Executable.ancestorQ (Job G side b) _ (jobOrder E side b) (jobDecidableLE E side b)
        (fun j => p j.edge) x + (1+1/(1+eta))*p x.edge := by
  rw [deadlines_value _ (by simp)]
  have h := DeadlinePreparation.ancestorScan_jobs E hG A hA P p hP side hs b x
  rw [DeadlinePreparation.ancestorScan_value, fastChild_eq] at h
  rw [h,hP,DeadlinePreparation.vertexLength_child]

 theorem operational_effective_jobs (hG : G.IsTree) (A : BoolMatrix n)
    (hA : ∀ a v, A[a][v]=ancestryBool G r hG a v)
    (D : Vector ℚ n) (side : G.edgeSet → Bool) (hs : RootSides G r side)
    (b : Bool) (x : Job G side b) :
    (effectiveCell (List.finRange n) A D (child E x.edge).val).value =
      @Executable.effectiveQ (Job G side b) _ _ (jobOrder E side b) (jobDecidableLE E side b)
        (fun j => D[(child E j.edge).val]) x := by
  classical
  letI := jobOrder E side b
  letI := jobDecidableLE E side b
  apply le_antisymm
  · obtain ⟨w,hw,he⟩ := Executable.effectiveQ_witness
      (fun j : Job G side b => D[(child E j.edge).val]) x
    rw [he]
    apply effectiveCell_le _ (by simp)
    rw [hA,ancestryBool_iff G r hG E]
    exact hw
  · change _ ≤ (minimumScan A[(child E x.edge).val] D (List.finRange n)
      D[(child E x.edge).val]).value
    apply minimumScan_lower
    · exact Executable.effectiveQ_le _ (le_refl x)
    · intro w _ hw
      rw [hA,ancestryBool_iff G r hG E] at hw
      obtain ⟨hn,hsame⟩ := side_ancestor E side hs (child E x.edge) hw
      rw [child_edge] at hsame
      let y : Job G side b := ⟨E.edge ⟨w,hn⟩,hsame.symm.trans x.onSide⟩
      have hc : child E y.edge = ⟨w,hn⟩ := E.edgeEquiv.symm_apply_apply _
      have hxy : x≤y := by change E.Ancestor _ _; simpa [hc] using hw
      simpa [hc] using Executable.effectiveQ_le (fun j : Job G side b => D[(child E j.edge).val]) hxy

 theorem demand_jobs_vertices (side : G.edgeSet → Bool) (b : Bool)
    (S : Vector Bool n) (hS : ∀ e, S[(child E e).val]=side e)
    (P Q : Vector ℚ n) (p q : G.edgeSet → ℚ)
    (hP : ∀ e, P[(child E e).val]=p e) (hr : P[r]=0)
    (hQ : ∀ e, Q[(child E e).val]=q e) (threshold : ℚ) :
    (demandScan S P Q b threshold (List.finRange n)).value =
      ∑ j ∈ univ.filter (fun j : Job G side b => q j.edge≤threshold), p j.edge := by
  classical
  rw [demandScan_value, ← List.sum_toFinset _ (List.nodup_finRange n),List.toFinset_finRange]
  have hfilter : (∑ w : Fin n, if S[w]=b ∧ Q[w]≤threshold then P[w] else 0) =
      ∑ w ∈ univ.filter (fun w : Fin n => w≠r ∧ S[w]=b ∧ Q[w]≤threshold), P[w] := by
    rw [sum_filter]
    apply sum_congr rfl
    intro w _
    by_cases hw : w=r
    · subst w; simp [hr]
    · simp [hw]
  rw [hfilter]
  symm
  apply sum_bij (fun j _ => (child E j.edge).val)
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(child E j.edge).property,
      (hS j.edge).trans j.onSide,by simpa [hQ] using (mem_filter.mp hj).2⟩
  · intro j hj k hk he
    apply Job.ext
    exact E.edgeEquiv.symm.injective (Subtype.ext he)
  · intro w hw
    obtain ⟨_,hn,hs,hq⟩ := mem_filter.mp hw
    let e := E.edge ⟨w,hn⟩
    have hc : child E e = ⟨w,hn⟩ := E.edgeEquiv.symm_apply_apply _
    have hse : side e=b := by
      have hh := hS e
      simp only [hc] at hh
      exact hh.symm.trans hs
    refine ⟨⟨e,hse⟩, mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · have hh := hQ e
      simp only [hc] at hh
      exact hh ▸ hq
    · exact congrArg Subtype.val hc
  · intro j hj
    exact (hP j.edge).symm

 theorem operational_check_jobs (side : G.edgeSet → Bool)
    (S : Vector Bool n) (hS : ∀ e, S[(child E e).val]=side e)
    (P D Q : Vector ℚ n) (p : G.edgeSet → ℚ)
    (hP : ∀ e, P[(child E e).val]=p e) (hr : P[r]=0)
    (hQ : ∀ b (x : Job G side b), Q[(child E x.edge).val] =
      @Executable.effectiveQ (Job G side b) _ _ (jobOrder E side b) (jobDecidableLE E side b)
        (fun j => D[(child E j.edge).val]) x) :
    (allThresholds (List.finRange n) S P Q r (List.finRange n)).value=true ↔
      ∀ b, @Executable.check (Job G side b) _ _ (jobOrder E side b) (jobDecidableLE E side b)
        (fun j => p j.edge) (fun j => D[(child E j.edge).val])=true := by
  classical
  rw [allThresholds_value]
  simp only [List.mem_finRange,true_implies]
  have hsum (b : Bool) (x : Job G side b) :
      ((List.finRange n).map (fun w => if S[w]=S[(child E x.edge).val] ∧
          Q[w]≤Q[(child E x.edge).val] then P[w] else 0)).sum =
      ∑ j ∈ univ.filter (fun j : Job G side b => Q[(child E j.edge).val]≤Q[(child E x.edge).val]),
        p j.edge := by
    rw [hS,x.onSide]
    exact (demandScan_value S P Q b _ _).symm.trans
      (demand_jobs_vertices E side b S hS P Q p
        (fun e => Q[(child E e).val]) hP hr (fun _ => rfl) _)
  constructor
  · intro h b
    simp only [Executable.check,decide_eq_true_eq]
    intro x
    have hh := h (child E x.edge).val (child E x.edge).property
    rw [hsum b x] at hh
    simpa only [hQ] using hh
  · intro h v hv
    let e := E.edge ⟨v,hv⟩
    let x : Job G side (side e) := ⟨e,rfl⟩
    have hc : child E x.edge = ⟨v,hv⟩ := E.edgeEquiv.symm_apply_apply _
    have hh := h (side e)
    simp only [Executable.check,decide_eq_true_eq] at hh
    have hx := hh x
    have hx' : (∑ j ∈ univ.filter (fun j : Job G side (side e) =>
        Q[(child E j.edge).val]≤Q[(child E x.edge).val]),p j.edge)≤Q[(child E x.edge).val] := by
      simpa only [hQ] using hx
    rw [← hsum (side e) x] at hx'
    simpa only [hc] using hx'

 theorem operational_margin_check (hG : G.IsTree) (A : BoolMatrix n)
    (hA : ∀ a v, A[a][v]=ancestryBool G r hG a v)
    (P : Vector ℚ n) (p : G.edgeSet → ℚ)
    (hP : ∀ v, P[v]=DeadlinePreparation.vertexLength E p v)
    (side : G.edgeSet → Bool) (hs : RootSides G r side)
    (S : Vector Bool n) (hS : ∀ e, S[(child E e).val]=side e) (eta : ℚ) :
    (allThresholds (List.finRange n) S P
      (effectives (List.finRange n) A (deadlines (List.finRange n) A P r eta).value).value
      r (List.finRange n)).value=true ↔ treeMarginCheck E side p eta=true := by
  let D := (deadlines (List.finRange n) A P r eta).value
  let Q := (effectives (List.finRange n) A D).value
  have hp (e : G.edgeSet) : P[(child E e).val]=p e := by
    rw [hP,DeadlinePreparation.vertexLength_child]
  have hr : P[r]=0 := by rw [hP];simp [DeadlinePreparation.vertexLength]
  have hq (b : Bool) (x : Job G side b) : Q[(child E x.edge).val] =
      @Executable.effectiveQ (Job G side b) _ _ (jobOrder E side b) (jobDecidableLE E side b)
        (fun j => D[(child E j.edge).val]) x := by
    rw [show Q=(effectives (List.finRange n) A D).value from rfl,
      effectives,tabulate_get _ _ _ _ (by simp)]
    exact operational_effective_jobs E hG A hA D side hs b x
  rw [operational_check_jobs E side S hS P D Q p hp hr hq]
  have hd (b : Bool) (x : Job G side b) := operational_deadline_jobs E hG A hA P p hP side hs eta b x
  change (∀ b, @Executable.check (Job G side b) _ _ (jobOrder E side b) (jobDecidableLE E side b)
    (fun j => p j.edge) (fun j => D[(child E j.edge).val])=true) ↔ _
  have hh (b : Bool) : @Executable.check (Job G side b) _ _ (jobOrder E side b) (jobDecidableLE E side b)
      (fun j => p j.edge) (fun j => D[(child E j.edge).val]) = sideMarginCheck E side p eta b := by
    letI := jobOrder E side b
    letI := jobDecidableLE E side b
    change _ = Executable.check _ _
    congr 1
    funext x
    exact hd b x
  simp only [hh,treeMarginCheck,Bool.and_eq_true]
  exact Bool.forall_bool

end ExactPath.OrderedPattern.Scheduling.Operational
