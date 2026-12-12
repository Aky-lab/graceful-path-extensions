import ExactPath.TipGapFiniteInsertion

namespace ExactPath.TipGap.Finite

/-- A total decoding function; counted tables are subsequently proved to be
permutations, so the fallback is never used at a valid vertex. -/
def tableFunction {n : ℕ} (t : List (Fin (n+1))) (i : Fin (n+1)) : Fin (n+1) :=
  t.getD i.val 0

@[simp] theorem tableFunction_ofFn {n : ℕ} (f : Fin (n+1) → Fin (n+1)) :
    tableFunction (List.ofFn f)=f := by
  funext i
  simp only [tableFunction,List.getD_eq_getElem?_getD,List.getElem?_ofFn,
    dif_pos i.isLt,Option.getD_some]

theorem permutation_table {n : ℕ} (f : Fin n ≃ Fin n) :
    (List.ofFn f).Perm (List.finRange n) := by
  apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr f.injective) (List.nodup_finRange n)).mpr
  intro x
  simp only [List.mem_ofFn,List.mem_finRange,iff_true]
  exact f.surjective x

theorem realize_permutation_table {n : ℕ} (t : List (Fin n)) (ht : t.Perm (List.finRange n)) :
    ∃ f : Fin n ≃ Fin n, List.ofFn f=t := by
  classical
  have hlen : t.length=n := by simpa using ht.length_eq
  have hnd : t.Nodup := ht.nodup_iff.mpr (List.nodup_finRange n)
  have hall : ∀ v : Fin n, v∈t := fun v => ht.mem_iff.mpr (List.mem_finRange v)
  let e : Fin n ≃ Fin n := (finCongr hlen.symm).trans
    (List.Nodup.getEquivOfForallMemList t hnd hall)
  refine ⟨e,?_⟩
  apply List.ext_getElem
  · simpa using hlen.symm
  · intro i hi hi'
    simp only [List.getElem_ofFn]
    rfl

def tableGood {n : ℕ} (p : ParentCode n) (t : List (Fin (n+1))) : Prop :=
  (codeLengths p (fun v => (tableFunction t v).val)).Nodup
instance {n : ℕ} (p : ParentCode n) (t : List (Fin (n+1))) : Decidable (tableGood p t) := by
  unfold tableGood
  infer_instance

/-- Sharding on the first two named vertices keeps kernel reductions small.
The completion below proves this covers all literal permutations. The structurally
recursive `permutations'` definition supports direct kernel reduction. -/
def pairTables {n : ℕ} (p : ParentCode n) (a b : Fin (n+1)) : List (List (Fin (n+1))) :=
  if a=b then [] else
    ((((List.finRange (n+1)).erase a).erase b).permutations'.map (fun t => a::b::t)).filter (tableGood p)

def countedTables {n : ℕ} (p : ParentCode n) : List (List (Fin (n+1))) :=
  (List.finRange (n+1)).flatMap fun a => (List.finRange (n+1)).flatMap fun b => pairTables p a b

theorem pairTables_perm {n : ℕ} {p : ParentCode n} {a b : Fin (n+1)}
    {t : List (Fin (n+1))} (ht : t∈pairTables p a b) : t.Perm (List.finRange (n+1)) := by
  unfold pairTables at ht
  split_ifs at ht with hab
  · simp at ht
  · obtain ⟨ht,_⟩ := List.mem_filter.mp ht
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ht
    have hp := List.mem_permutations'.mp hl
    have hb : b∈(List.finRange (n+1)).erase a := by
      simp [List.mem_erase_of_ne (Ne.symm hab)]
    exact ((hp.cons b).trans (List.perm_cons_erase hb).symm).cons a |>.trans
      (List.perm_cons_erase (List.mem_finRange a)).symm

theorem countedTables_complete {n : ℕ} (hn : 1≤n) {p : ParentCode n} (hp : GoodParent p)
    (f : GracefulLabeling (codeGraph p) n) : List.ofFn f.label ∈ countedTables p := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  let a := f.label 0
  let b := f.label (Fin.succ (0 : Fin (k+1)))
  have hab : a≠b := by
    intro h
    have hh := congrArg Fin.val (f.label.injective h)
    change 0 = 1 at hh
    omega
  have hp0 := permutation_table f.label
  have hp1 := hp0.trans (List.perm_cons_erase (List.mem_finRange a))
  rw [List.ofFn_succ] at hp1
  have hp2 := hp1.cons_inv
  have hb : b∈(List.finRange (k+2)).erase a := by
    simp [List.mem_erase_of_ne (Ne.symm hab)]
  have hp3 := hp2.trans (List.perm_cons_erase hb)
  rw [List.ofFn_succ] at hp3
  have hp4 := hp3.cons_inv
  apply List.mem_flatMap.mpr
  refine ⟨a,List.mem_finRange _,List.mem_flatMap.mpr ⟨b,List.mem_finRange _,?_⟩⟩
  rw [pairTables,if_neg hab]
  apply List.mem_filter.mpr
  refine ⟨?_,?_⟩
  · apply List.mem_map.mpr
    refine ⟨_,List.mem_permutations'.mpr hp4,?_⟩
    simp only [List.ofFn_succ,a,b]
  · change decide (tableGood p (List.ofFn f.label))=true
    apply decide_eq_true
    simpa only [tableGood,tableFunction_ofFn] using codeLengths_graceful hp f

theorem countedTables_sound {n : ℕ} {p : ParentCode n} (hp : GoodParent p)
    {t : List (Fin (n+1))} (ht : t∈countedTables p) :
    ∃ f : GracefulLabeling (codeGraph p) n, List.ofFn f.label=t := by
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp ht
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp ha
  have hperm := pairTables_perm hb
  have hgood : tableGood p t := by
    unfold pairTables at hb
    split_ifs at hb
    · simp at hb
    · exact of_decide_eq_true (List.mem_filter.mp hb).2
  obtain ⟨e,he⟩ := realize_permutation_table t hperm
  rw [← he,tableGood,tableFunction_ofFn] at hgood
  obtain ⟨f,hf⟩ := (codeLengths_iff_graceful hp e).mp hgood
  exact ⟨f,by rw [hf]; exact he⟩

end ExactPath.TipGap.Finite
