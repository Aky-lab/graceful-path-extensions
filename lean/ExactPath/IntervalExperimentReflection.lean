import ExactPath.IntervalExperimentCatalogueBounds

/-! Canonical global reflection, independently of any finite enumeration.
The literal procedure's normalization is idempotent and identifies exactly one
of each reflected pair among its reachable, sorted states. -/
namespace ExactPath.IntervalExperiment

private def chooseLex (a b : Order) : Order := if lexLE a b then a else b

private theorem chooseLex_comm (a b : Order) : chooseLex a b=chooseLex b a := by
  have hs : compare b a=(compare a b).swap := Std.OrientedOrd.eq_swap
  cases h : compare a b with
  | lt => simp [chooseLex,lexLE,h,hs]
  | gt => simp [chooseLex,lexLE,h,hs]
  | eq =>
    have hab : a=b := Std.LawfulEqOrd.eq_of_compare h
    subst b
    rfl

/-- Sorted global rank reflection at an explicitly specified maximum rank. -/
def reflection (m : ℕ) (es : Order) : Order := sortEdges (reflectEdges m es)

@[simp] theorem reflection_length (m : ℕ) (es : Order) : (reflection m es).length=es.length := by
  simp [reflection,reflectEdges]

 theorem sortEdges_idempotent (es : Order) : sortEdges (sortEdges es)=sortEdges es :=
  sortEdges_eq_of_perm (sortEdges_perm es)

 theorem bounded_sort {n : ℕ} {es : Order} (h : Bounded n es) : Bounded n (sortEdges es) :=
  fun e he=>h e ((sortEdges_mem e es).mp he)

 theorem bounded_orient_id {n : ℕ} {es : Order} (h : Bounded n es) :
    es.map orientEdge=es := by
  conv_rhs => rw [← List.map_id es]
  apply List.map_congr_left
  intro e he
  have hh := (h e he).1.le
  simp [orientEdge,min_eq_left hh,max_eq_right hh]

 theorem reflection_sort (m : ℕ) (es : Order) : reflection m (sortEdges es)=reflection m es :=
  sortEdges_eq_of_perm ((sortEdges_perm es).map (fun e : Edge=>(m-e.2,m-e.1)))

 theorem reflectEdges_involutive {m : ℕ} {es : Order} (h : Bounded (m+1) es) :
    reflectEdges m (reflectEdges m es)=es := by
  simp only [reflectEdges,List.map_map]
  conv_rhs => rw [← List.map_id es]
  apply List.map_congr_left
  intro e he
  have hh := h e he
  apply Prod.ext <;> dsimp only [Function.comp_def,id_eq] <;> omega

 theorem reflection_involutive {m : ℕ} {es : Order} (h : Bounded (m+1) es) :
    reflection m (reflection m es)=sortEdges es := by
  change reflection m (sortEdges (reflectEdges m es))=sortEdges es
  rw [reflection_sort]
  change sortEdges (reflectEdges m (reflectEdges m es))=sortEdges es
  rw [reflectEdges_involutive h]

 theorem reflection_bounded {m : ℕ} {es : Order} (h : Bounded (m+1) es) :
    Bounded (m+1) (reflection m es) := by
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ((sortEdges_mem _ _).mp he)
  have hh := h a ha
  dsimp only
  omega

private theorem normalize_of_bounded {es : Order} (h : Bounded (es.length+1) es) :
    normalize es=chooseLex (sortEdges es) (reflection es.length es) := by
  unfold normalize
  rw [bounded_orient_id h]
  change chooseLex (sortEdges es) (reflection es.length (sortEdges es))=_
  rw [reflection_sort]

 theorem normalize_sort {es : Order} (h : Bounded (es.length+1) es) :
    normalize (sortEdges es)=normalize es := by
  have hs : Bounded ((sortEdges es).length+1) (sortEdges es) := by
    simpa using bounded_sort h
  rw [normalize_of_bounded hs,normalize_of_bounded h,sortEdges_length,
    sortEdges_idempotent,reflection_sort]

/-- The literal normalization gives the same answer after global reflection. -/
theorem normalize_reflection {es : Order} (h : Bounded (es.length+1) es) :
    normalize (reflection es.length es)=normalize es := by
  have hr : Bounded ((reflection es.length es).length+1) (reflection es.length es) := by
    simpa using reflection_bounded h
  rw [normalize_of_bounded hr,normalize_of_bounded h,reflection_length]
  have hs : sortEdges (reflection es.length es)=reflection es.length es :=
    sortEdges_idempotent _
  rw [hs,reflection_involutive h]
  exact chooseLex_comm _ _

/-- Normalization of a well-formed edge tuple is idempotent. -/
theorem normalize_idempotent {es : Order} (h : Bounded (es.length+1) es) :
    normalize (normalize es)=normalize es := by
  have hc : normalize es=sortEdges es ∨ normalize es=reflection es.length es := by
    rw [normalize_of_bounded h]
    unfold chooseLex
    split <;> simp
  rcases hc with hc | hc
  · rw [hc]
    exact (normalize_sort h).trans hc
  · rw [hc]
    exact (normalize_reflection h).trans hc

/-- Every reachable representative is already canonical, not merely sorted. -/
theorem Reachable.normalized {n : ℕ} {es : Order} (h : Reachable n es) : normalize es=es := by
  induction h with
  | singleton => rfl
  | @join n size outer inside cut hs hn hout hin hc flip _ _ =>
    have hb := (join_raw_invariants hs hn hout.length.2 hin.length.2
      hout.bounded hin.bounded hout.nodup hin.nodup hc flip).1
    have hl : (raised outer size cut.gap ++ [cut.bridge] ++
        placeInner inside size cut.gap flip).length+1=n := by
      have ho := hout.length.2
      have hi := hin.length.2
      cases flip <;> simp [raised,placeInner] <;> omega
    change normalize (normalize _)=normalize _
    apply normalize_idempotent
    simpa only [hl] using hb

/-- Distinct counted representatives cannot be related by global reflection.
Thus literal state counts are also counts modulo that reflection. -/
theorem Reachable.eq_of_reflection {n : ℕ} {es fs : Order}
    (he : Reachable n es) (hf : Reachable n fs)
    (hreflect : fs=sortEdges (reflectEdges (n-1) es)) : es=fs := by
  have hn : n-1=es.length := by have := he.length.2;omega
  have hb : Bounded (es.length+1) es := by simpa only [he.length.2] using he.bounded
  have hh : normalize fs=normalize es := by
    rw [hreflect,hn]
    exact normalize_reflection hb
  rw [he.normalized,hf.normalized] at hh
  exact hh.symm

end ExactPath.IntervalExperiment
