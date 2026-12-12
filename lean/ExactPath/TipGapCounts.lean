import ExactPath.TipGapCountCertificates
import ExactPath.TipGapInsertionExact
import ExactPath.TipGapRealization
import Mathlib.Data.List.NodupEquivFin

/-! Exact named-order counts. Lists below retain all four distinct leaf names;
completeness and nonduplication are proved, not assumed from Python output. -/
namespace ExactPath.TipGap
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem representatives_sound {c : Core} (hc : c ∈ representatives) : CoreGraceful c := by
  exact of_decide_eq_true ((List.all_eq_true.mp representatives_valid) c hc)

theorem core_mem_representatives (c : Core) (hc : CoreGraceful c) : c ∈ representatives := by
  obtain ⟨f,hf⟩ := core_realizable c hc
  rw [← hf]
  exact actual_core_mem f

theorem leafRanks_length {c : Core} (hc : CoreGraceful c) : (leafRanks c).length = 4 := by
  obtain ⟨f,hf⟩ := core_realizable c hc
  rw [← hf]
  simpa [namedLeaves] using (leafRanks_perm f.label).length_eq

def namedTables (c : Core) : List (List (Fin 10)) :=
  (leafRanks c).permutations.map (fun l => coreVertices c ++ l)

def allNamedTables : List (List (Fin 10)) := representatives.flatMap namedTables

theorem namedTables_length {c : Core} (hc : CoreGraceful c) : (namedTables c).length = 24 := by
  simp [namedTables, List.length_permutations, leafRanks_length hc, Nat.factorial]

theorem namedTables_nodup (c : Core) : (namedTables c).Nodup := by
  apply (List.nodup_permutations _ ((List.nodup_finRange 10).filter _)).map
  exact fun _ _ h => List.append_cancel_left h

@[simp] theorem take_core_append (c : Core) (l : List (Fin 10)) :
    (coreVertices c ++ l).take 6 = coreVertices c := by
  simpa only [coreVertices,List.length_ofFn] using
    (List.take_append_length (l₁:=coreVertices c) (l₂:=l))

theorem namedTables_disjoint {c d : Core} (hcd : c ≠ d) :
    List.Disjoint (namedTables c) (namedTables d) := by
  intro t htc htd
  obtain ⟨lc, _, hc⟩ := List.mem_map.mp htc
  obtain ⟨ld, _, hd⟩ := List.mem_map.mp htd
  have he := hc.trans hd.symm
  have ht := congrArg (List.take 6) he
  have heq : coreVertices c = coreVertices d := by
    simpa only [take_core_append] using ht
  exact hcd (List.ofFn_injective heq)

theorem allNamedTables_nodup : allNamedTables.Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun c _ => namedTables_nodup c, ?_⟩
  exact representatives_nodup.imp (fun h => namedTables_disjoint h)

theorem flatMap_length_constant {α β : Type*} (l : List α) (g : α → List β) (k : ℕ)
    (h : ∀ x ∈ l, (g x).length = k) : (l.flatMap g).length = l.length*k := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs := ih (fun y hy => h y (by simp [hy]))
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hx,hs,Nat.add_mul,Nat.one_mul]
    omega

/-- 48 inequivalent core orders, each with 4! distinct named-leaf assignments. -/
theorem named_graceful_order_count : allNamedTables.length = 1152 := by
  have h := flatMap_length_constant representatives namedTables 24
    (fun c hc => namedTables_length (representatives_sound hc))
  simpa only [representatives_length] using h

theorem table_decomposition (f : Fin 10 → Fin 10) :
    List.ofFn f = coreVertices (coreOf f) ++ namedLeaves f := by
  simp [coreVertices, coreOf, namedLeaves, List.ofFn_succ]

/-- Every initial graceful order of all ten named vertices is counted. -/
theorem namedTables_complete (f : GracefulLabeling tenGraph 9) :
    List.ofFn f.label ∈ allNamedTables := by
  apply List.mem_flatMap.mpr
  refine ⟨coreOf f.label, actual_core_mem f, ?_⟩
  apply List.mem_map.mpr
  refine ⟨namedLeaves f.label, List.mem_permutations.mpr (leafRanks_perm f.label).symm, ?_⟩
  exact (table_decomposition f.label).symm

theorem label_table_perm (f : Fin 10 ≃ Fin 10) :
    (List.ofFn f).Perm (List.finRange 10) := by
  apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr f.injective)
    (List.nodup_finRange 10)).mpr
  intro x
  simp only [List.mem_ofFn, List.mem_finRange, iff_true]
  exact f.surjective x

theorem namedTable_perm {c : Core} (hc : CoreGraceful c) {t : List (Fin 10)}
    (ht : t ∈ namedTables c) : t.Perm (List.finRange 10) := by
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ht
  have hlp := List.mem_permutations.mp hl
  obtain ⟨f,hf⟩ := core_realizable c hc
  have hleaf := leafRanks_perm f.label
  rw [hf] at hleaf
  have h := (hlp.trans hleaf).append_left (coreVertices c)
  have htable := table_decomposition f.label
  rw [hf] at htable
  rw [← htable] at h
  exact h.trans (label_table_perm f.label)

theorem permutation_table_realizable (t : List (Fin 10))
    (ht : t.Perm (List.finRange 10)) :
    ∃ σ : Fin 10 ≃ Fin 10, List.ofFn σ = t := by
  classical
  have hlen : t.length = 10 := by simpa using ht.length_eq
  have hnd : t.Nodup := ht.nodup_iff.mpr (List.nodup_finRange 10)
  have hall : ∀ x : Fin 10, x ∈ t := fun x => ht.mem_iff.mpr (List.mem_finRange x)
  let σ : Fin 10 ≃ Fin 10 := (finCongr hlen.symm).trans
    (List.Nodup.getEquivOfForallMemList t hnd hall)
  refine ⟨σ, ?_⟩
  apply List.ext_getElem
  · simpa using hlen.symm
  · intro i hi hi'
    simp only [List.getElem_ofFn]
    rfl

/-- Every counted table is the literal vertex-rank table of an actual graceful
labeling; together with completeness and nonduplication this makes 1152 an
exact count, rather than just an upper bound or a list length. -/
theorem namedTables_sound {t : List (Fin 10)} (ht : t ∈ allNamedTables) :
    ∃ f : GracefulLabeling tenGraph 9, List.ofFn f.label = t := by
  obtain ⟨c,hc,htc⟩ := List.mem_flatMap.mp ht
  have hcg := representatives_sound hc
  obtain ⟨σ,hσ⟩ := permutation_table_realizable t (namedTable_perm hcg htc)
  obtain ⟨l,_,hl⟩ := List.mem_map.mp htc
  have htake := congrArg (List.take 6) (hσ.trans hl.symm)
  rw [table_decomposition σ] at htake
  have hcore : coreOf σ = c := by
    apply List.ofFn_injective
    simpa only [take_core_append] using htake
  obtain ⟨f,hf⟩ := graceful_of_core σ (hcore.symm ▸ hcg)
  exact ⟨f, by rw [hf]; exact hσ⟩

def firstNamedRecords : List (List (Fin 10) × ℕ) :=
  firstCoreRecords.flatMap fun ch => (namedTables ch.1).map (fun t => (t,ch.2))

/-- Each successful core insertion retains all 4! distinguishable old leaf
assignments, hence 384 literal first insertions. -/
theorem first_named_record_count : firstNamedRecords.length = 384 := by
  have hh := flatMap_length_constant firstCoreRecords
    (fun ch => (namedTables ch.1).map (fun t => (t,ch.2))) 24 (by
      intro ch hch
      obtain ⟨c,hc,hch⟩ := List.mem_flatMap.mp hch
      obtain ⟨h,_,rfl⟩ := List.mem_map.mp hch
      simpa using namedTables_length (representatives_sound hc))
  simpa only [first_core_record_count] using hh

def jointNamedTables : List (List (Fin 10)) := jointCores.flatMap namedTables

theorem joint_named_order_count : jointNamedTables.length = 144 := by
  have hh := flatMap_length_constant jointCores namedTables 24 (by
    intro c hc
    exact namedTables_length (representatives_sound (List.mem_filter.mp hc).1))
  simpa only [joint_core_order_count] using hh

theorem jointNamedTables_nodup : jointNamedTables.Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun c _ => namedTables_nodup c, ?_⟩
  exact (representatives_nodup.filter _).imp (fun h => namedTables_disjoint h)


theorem namedTable_of_label (f : Fin 10 ≃ Fin 10) :
    List.ofFn f ∈ namedTables (coreOf f) := by
  apply List.mem_map.mpr
  exact ⟨namedLeaves f,List.mem_permutations.mpr (leafRanks_perm f).symm,
    (table_decomposition f).symm⟩

theorem namedTable_core (f : Fin 10 ≃ Fin 10) {c : Core}
    (ht : List.ofFn f ∈ namedTables c) : coreOf f = c := by
  obtain ⟨l,_,hl⟩ := List.mem_map.mp ht
  have htake := congrArg (List.take 6) hl
  rw [table_decomposition f] at htake
  apply List.ofFn_injective
  simpa only [take_core_append] using htake.symm

theorem firstCoreRecords_nodup : firstCoreRecords.Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨?_,representatives_nodup.imp ?_⟩
  · intro c _
    apply ((List.nodup_range (n := 11)).filter _).map
    intro x y h
    exact congrArg Prod.snd h
  · intro c d hcd z hzc hzd
    obtain ⟨x,_,hx⟩ := List.mem_map.mp hzc
    obtain ⟨y,_,hy⟩ := List.mem_map.mp hzd
    exact hcd (congrArg Prod.fst (hx.trans hy.symm))

theorem firstNamedRecords_nodup : firstNamedRecords.Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨?_,firstCoreRecords_nodup.imp ?_⟩
  · intro ch _
    apply (namedTables_nodup ch.1).map
    intro x y h
    exact congrArg Prod.fst h
  · intro ch dh hne z hzc hzd
    obtain ⟨t,ht,hzt⟩ := List.mem_map.mp hzc
    obtain ⟨s,hs,hzs⟩ := List.mem_map.mp hzd
    have heq := hzt.trans hzs.symm
    have hts := congrArg Prod.fst heq
    have hh := congrArg Prod.snd heq
    by_cases hc : ch.1=dh.1
    · exact hne (Prod.ext hc hh)
    · apply namedTables_disjoint hc ht
      change t = s at hts
      rw [hts]
      exact hs

theorem firstNamedRecords_complete (f : GracefulLabeling tenGraph 9) (h : Fin 11)
    (F : GracefulLabeling oneGraph 10)
    (layout : ∀ v, (F.label v).val = oneRank f.label h v) :
    (List.ofFn f.label,h.val) ∈ firstNamedRecords := by
  apply List.mem_flatMap.mpr
  refine ⟨(coreOf f.label,h.val),?_,?_⟩
  · apply List.mem_flatMap.mpr
    refine ⟨coreOf f.label,actual_core_mem f,?_⟩
    apply List.mem_map.mpr
    refine ⟨h.val,?_,rfl⟩
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr h.isLt,
      decide_eq_true (first_nodup_of_graceful f.label h F layout)⟩
  · exact List.mem_map.mpr ⟨List.ofFn f.label,namedTable_of_label f.label,rfl⟩

theorem firstNamedRecords_sound {record : List (Fin 10) × ℕ}
    (hr : record ∈ firstNamedRecords) :
    ∃ f : GracefulLabeling tenGraph 9, ∃ h : Fin 11,
      record = (List.ofFn f.label,h.val) ∧
      ∃ F : GracefulLabeling oneGraph 10,
        ∀ v, (F.label v).val = oneRank f.label h v := by
  obtain ⟨ch,hch,hmap⟩ := List.mem_flatMap.mp hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hmap
  obtain ⟨c,hc,hmap⟩ := List.mem_flatMap.mp hch
  obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hmap
  obtain ⟨hbound,hgood⟩ := List.mem_filter.mp hh
  obtain ⟨f,hf⟩ := namedTables_sound (List.mem_flatMap.mpr ⟨c,hc,ht⟩)
  have hcore : coreOf f.label = c := namedTable_core f.label (hf.symm ▸ ht)
  let hfin : Fin 11 := ⟨h,List.mem_range.mp hbound⟩
  refine ⟨f,hfin,?_,?_⟩
  · change (t,h) = (List.ofFn f.label,h)
    rw [hf]
  · apply (first_test_iff_graceful f.label hfin).mp
    change (firstLengths (coreOf f.label) h).Nodup
    rw [hcore]
    exact of_decide_eq_true hgood

theorem jointNamedTables_complete (f : GracefulLabeling tenGraph 9)
    (x y : Fin 12) (hxy : x ≠ y) (F : GracefulLabeling twoGraph 11)
    (layout : ∀ v, (F.label v).val = finalRank f.label (openTwo x y) x y v) :
    List.ofFn f.label ∈ jointNamedTables := by
  apply List.mem_flatMap.mpr
  refine ⟨coreOf f.label,?_,namedTable_of_label f.label⟩
  apply List.mem_filter.mpr
  refine ⟨actual_core_mem f,?_⟩
  apply List.any_eq_true.mpr
  refine ⟨x.val,List.mem_range.mpr x.isLt,?_⟩
  apply List.any_eq_true.mpr
  refine ⟨y.val,List.mem_range.mpr y.isLt,?_⟩
  apply decide_eq_true
  exact ⟨fun h => hxy (Fin.ext h),final_nodup_of_graceful f.label _ _ _ F layout⟩

theorem jointNamedTables_sound {t : List (Fin 10)} (ht : t ∈ jointNamedTables) :
    ∃ f : GracefulLabeling tenGraph 9, List.ofFn f.label = t ∧
      ∃ x y : Fin 12, x ≠ y ∧ ∃ F : GracefulLabeling twoGraph 11,
        ∀ v, (F.label v).val = finalRank f.label (openTwo x y) x y v := by
  obtain ⟨c,hc,htc⟩ := List.mem_flatMap.mp ht
  obtain ⟨hcrep,hj⟩ := List.mem_filter.mp hc
  obtain ⟨x,hx,hy⟩ := List.any_eq_true.mp hj
  obtain ⟨y,hy,hgood⟩ := List.any_eq_true.mp hy
  obtain ⟨hne,hgood⟩ := of_decide_eq_true hgood
  obtain ⟨f,hf⟩ := namedTables_sound (List.mem_flatMap.mpr ⟨c,hcrep,htc⟩)
  have hcore : coreOf f.label = c := namedTable_core f.label (hf.symm ▸ htc)
  let xf : Fin 12 := ⟨x,List.mem_range.mp hx⟩
  let yf : Fin 12 := ⟨y,List.mem_range.mp hy⟩
  have hxy : xf ≠ yf := fun h => hne (congrArg Fin.val h)
  refine ⟨f,hf,xf,yf,hxy,?_⟩
  apply (joint_test_iff_graceful f.label xf yf hxy).mp
  change Joint (coreOf f.label) x y
  simpa only [hcore] using hgood

end ExactPath.TipGap
