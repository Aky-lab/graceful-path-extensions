import ExactPath.OrderedSchedulingOperationalEvaluator

/-! The charged evaluator is sound and complete for actual rooted side/rank
Data, rather than for an abstract scheduling provider. -/
namespace ExactPath.OrderedPattern.Scheduling.Operational
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {r : Fin n}

 theorem lengths_value (E : RootedEdgeEncoding G r) (L : RatMatrix n)
    (p : G.edgeSet → ℚ) (hL : ∀ u v (h : G.Adj u v), L[u][v]=p ⟨s(u,v),h⟩)
    (P : Vector (Fin n) n) (hP : ∀ v, P[v]=E.parent v) (v : Fin n) :
    (lengths (List.finRange n) L P r).value[v]=DeadlinePreparation.vertexLength E p v := by
  rw [lengths,tabulate_get _ _ _ v (by simp),incomingLength_value]
  by_cases hv : v=r
  · subst v;simp [DeadlinePreparation.vertexLength]
  · simp only [if_neg hv,hP]
    rw [DeadlinePreparation.vertexLength,dif_pos hv]
    split_ifs
    · exact hL _ _ (E.parent_adj hv)
    · rw [hL v (E.parent v) (E.parent_adj hv).symm]
      congr 1
      apply Subtype.ext
      exact Sym2.eq_swap

 theorem rootCheck_correct (hG : G.IsTree) (hdeg : G.degree r≤3)
    (M : BoolMatrix n) (hM : ∀ u v, M[u][v]=decide (G.Adj u v))
    (L : RatMatrix n) (p : G.edgeSet → ℚ)
    (hL : ∀ u v (h : G.Adj u v), L[u][v]=p ⟨s(u,v),h⟩) (eta : ℚ) :
    (rootCheck (List.finRange n) masks.value M L eta (n*n+n+1) r).value=true ↔
      rootMarginCheck (computedEncoding G hG r) p eta=true := by
  classical
  let E := computedEncoding G hG r
  let setup := (prepare (List.finRange n) M r).value
  let parent := setup.1
  let A := setup.2
  let P := (lengths (List.finRange n) L parent r).value
  let D := (deadlines (List.finRange n) A P r eta).value
  let Q := (effectives (List.finRange n) A D).value
  let I := (branchIndices (List.finRange n) M parent r (n*n+n+1)).value
  have hp : ∀ v, parent[v]=parentExec G r hG v := by
    intro v
    exact parentArray_value (List.finRange n) (by simp) M G hM hG r v
  have ha : ∀ a v, A[a][v]=ancestryBool G r hG a v := by
    intro a v
    exact ancestryArray_value (List.finRange n) (by simp) M G hM hG parent r hp a v
  have hlen : ∀ v, P[v]=DeadlinePreparation.vertexLength E p v :=
    lengths_value E L p hL parent hp
  have hmask (mask : Vector Bool 3) :
      (allThresholds (List.finRange n) (sideArray (List.finRange n) I mask).value P Q r
        (List.finRange n)).value=true ↔
      treeMarginCheck E (sideFromBits E (maskBits E hdeg mask)) p eta=true := by
    apply operational_margin_check E hG A ha P p hlen _
      (BranchCost.sideFromBits_rootSides E _) _ _ eta
    intro e
    exact materialized_side hG M hM parent hp hdeg mask e
  change (maskBatch (List.finRange n) I P Q r masks.value).value=true ↔ _
  rw [maskBatch_value]
  simp only [hmask,rootMarginCheck,decide_eq_true_eq]
  constructor
  · rintro ⟨mask,_,hm⟩
    exact ⟨maskBits E hdeg mask,BranchCost.sideFromBits_rootSides E _,hm⟩
  · rintro ⟨bits,_,hb⟩
    obtain ⟨mask,hm,he⟩ := maskBits_surjective E hdeg bits
    exact ⟨mask,hm,by simpa only [he] using hb⟩

/-- Exact equivalence to existence of an actual root/side/rank witness. The
executable inputs are only the two initial matrices and a rational margin. -/
 theorem evaluate_correct (hG : G.IsTree) (hdeg : ∀ r, G.degree r≤3)
    (M : BoolMatrix n) (hM : ∀ u v, M[u][v]=decide (G.Adj u v))
    (L : RatMatrix n) (p : G.edgeSet → ℚ)
    (hL : ∀ u v (h : G.Adj u v), L[u][v]=p ⟨s(u,v),h⟩)
    (hp : ∀ e, 0<p e) (eta : ℚ) (heta : 0<1+eta) :
    (evaluate M L eta).value=true ↔
      ∃ D : Data G, D.RelativeMargin eta (fun e => (p e : ℝ)) := by
  simp only [evaluate,Run.value_bind,indices_value,branchFuel_value,rootBatch_value,List.mem_finRange,true_and]
  simp only [rootCheck_correct hG (hdeg _) M hM L p hL eta]
  simpa only [targetMarginCheck,decide_eq_true_eq] using
    targetMarginCheck_iff (computedEncoding G hG) p hp eta heta

/-- Correctness and the complete trace bound for one and the same evaluator. -/
 theorem evaluate_correct_and_cost (hG : G.IsTree) (hdeg : ∀ r, G.degree r≤3)
    (M : BoolMatrix n) (hM : ∀ u v, M[u][v]=decide (G.Adj u v))
    (L : RatMatrix n) (p : G.edgeSet → ℚ)
    (hL : ∀ u v (h : G.Adj u v), L[u][v]=p ⟨s(u,v),h⟩)
    (hp : ∀ e, 0<p e) (eta : ℚ) (heta : 0<1+eta) :
    ((evaluate M L eta).value=true ↔ ∃ D : Data G, D.RelativeMargin eta (fun e => (p e : ℝ))) ∧
    (evaluate M L eta).trace.length ≤ 30*n^6+10*n^5+16*n^4+152*n^3+154*n^2+67*n+47 :=
  ⟨evaluate_correct hG hdeg M hM L p hL hp eta heta,evaluate_cost M L eta⟩

end ExactPath.OrderedPattern.Scheduling.Operational
