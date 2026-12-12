import ExactPath.ValleyWeightedSpineCoordinates

namespace ExactPath.ValleyPattern.WeightedSpine
open scoped BigOperators
open PacketContraction
variable {n : ℕ} {A : Type} (attach : A → Fin (n+1))
variable (L : Fin n → ℕ) (S : A → ℕ) (hL : ∀i,0<L i) (hS : ∀a,0<S a)

@[simp] theorem edgeParent_spine_none (i : Fin n) :
    edgeParent n A attach (.inl i)=none ↔ i.val+1=n := by
  have hi := i.isLt
  simp only [edgeParent]
  split_ifs <;> simp_all <;> omega

@[simp] theorem edgeParent_spine_some (i j : Fin n) :
    edgeParent n A attach (.inl i)=some (.inl j) ↔ j.val=i.val+1 := by
  have hj := j.isLt
  simp only [edgeParent]
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega

@[simp] theorem edgeParent_arm_none (a : A) :
    edgeParent n A attach (.inr a)=none ↔ (attach a).val=n := by
  have ha := (attach a).isLt
  simp only [edgeParent]
  split_ifs <;> simp_all <;> omega

@[simp] theorem edgeParent_arm_some (a : A) (i : Fin n) :
    edgeParent n A attach (.inr a)=some (.inl i) ↔ i.val=(attach a).val := by
  have hi := i.isLt
  simp only [edgeParent]
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega

@[simp] theorem edgeParent_ne_arm (e : EdgeNames n A) (a : A) :
    edgeParent n A attach e≠some (.inr a) := by
  cases e <;> simp only [edgeParent] <;> split_ifs <;> simp

def embedSpine : SpineVertex L → (packets n A attach L S hL hS).Vertex
  | none => none
  | some ⟨i,j⟩ => some ⟨.inl i,j⟩

def embedArm (a : A) (j : Fin (S a)) : (packets n A attach L S hL hS).Vertex :=
  some ⟨.inr a,j⟩

 theorem spine_adjacency (x y : SpineVertex L) :
    (packets n A attach L S hL hS).graph.Adj
      (embedSpine attach L S hL hS x) (embedSpine attach L S hL hS y) ↔
    ((spineEquiv L x).val+1=(spineEquiv L y).val ∨
      (spineEquiv L y).val+1=(spineEquiv L x).val) := by
  classical
  cases x with
  | none => cases y with
    | none => simp [embedSpine,OrderedBranchPacketData.graph]
    | some y =>
      rcases y with ⟨i,j⟩
      have hb := (finSigmaFinEquiv ⟨i,j.rev⟩).isLt
      have hj := j.isLt
      simp only [embedSpine,OrderedBranchPacketData.graph,packets,edgeParent_spine_none,
        spineEquiv_none,spineEquiv_some,Fin.val_last,Fin.val_castSucc]
      have hh := coordinate_last_iff L hL i j.rev
      simp only [Fin.val_rev] at hh
      omega
  | some x =>
    rcases x with ⟨i,j⟩
    cases y with
    | none =>
      have hb := (finSigmaFinEquiv ⟨i,j.rev⟩).isLt
      have hj := j.isLt
      simp only [embedSpine,OrderedBranchPacketData.graph,packets,edgeParent_spine_none,
        spineEquiv_none,spineEquiv_some,Fin.val_last,Fin.val_castSucc]
      have hh := coordinate_last_iff L hL i j.rev
      simp only [Fin.val_rev] at hh
      omega
    | some y =>
      rcases y with ⟨i',j'⟩
      simp only [embedSpine,OrderedBranchPacketData.graph,packets,Sum.inl.injEq,
        edgeParent_spine_some,Sum.elim_inl,spineEquiv_some,Fin.val_castSucc]
      rw [coordinate_succ_iff L hL,coordinate_succ_iff L hL]
      simp only [Fin.val_rev]
      have hj := j.isLt
      have hj' := j'.isLt
      by_cases hi : i=i'
      · subst i'
        simp only [true_and,eq_self_iff_true]
        omega
      · have hi' : i'≠i := Ne.symm hi
        simp only [hi,hi',false_and,false_or]
        omega

 theorem some_eq_spineTip (i : Fin n) (k : Fin (L i)) (p : Fin (n+1)) :
    (some ⟨i,k⟩ : SpineVertex L)=spineTip L hL p ↔
      i.val=p.val ∧ k.val+1=L i := by
  classical
  unfold spineTip
  split_ifs with h
  · constructor
    · intro he
      have he' := Option.some.inj he
      have hi : i=(⟨p.val,h⟩ : Fin n) := congrArg Sigma.fst he'
      subst i
      have hk : k=pathLast (hL ⟨p.val,h⟩) := by simpa only [Sigma.mk.inj_iff, true_and, heq_eq_eq] using he'
      constructor
      · rfl
      · change k.val+1=L ⟨p.val,h⟩
        rw [hk]
        change L ⟨p.val,h⟩-1+1=L ⟨p.val,h⟩
        exact Nat.sub_add_cancel (hL ⟨p.val,h⟩)
    · rintro ⟨hi,hk⟩
      have he : i=(⟨p.val,h⟩ : Fin n) := Fin.ext hi
      subst i
      congr 2
      apply Fin.ext
      simp only [pathLast,Fin.val_mk]
      omega
  · simp only [Option.some_ne_none, false_iff,not_and]
    intro hi
    have := i.isLt
    omega

 theorem spine_arm_adjacency (x : SpineVertex L) (a : A) (j : Fin (S a)) :
    (packets n A attach L S hL hS).graph.Adj
      (embedSpine attach L S hL hS x) (embedArm attach L S hL hS a j) ↔
    (spineEquiv L x).val=prefixAt L (attach a) ∧ j.val=0 := by
  classical
  rw [spineEquiv_eq_prefix_iff L hL]
  cases x with
  | none =>
    have ha := (attach a).isLt
    simp only [embedSpine,embedArm,OrderedBranchPacketData.graph,packets,
      edgeParent_arm_none,spineTip]
    split_ifs with h <;> simp_all <;> omega
  | some x =>
    rcases x with ⟨i,k⟩
    rw [some_eq_spineTip]
    simp only [embedSpine,embedArm,OrderedBranchPacketData.graph,packets,
      Sum.inl_ne_inr,false_and,false_or,edgeParent_arm_some,edgeParent_ne_arm,
      Sum.elim_inl,or_false]
    tauto

 theorem arm_adjacency (a b : A) (i : Fin (S a)) (j : Fin (S b)) :
    (packets n A attach L S hL hS).graph.Adj
      (embedArm attach L S hL hS a i) (embedArm attach L S hL hS b j) ↔
      a=b ∧ (i.val+1=j.val ∨ j.val+1=i.val) := by
  simp [embedArm,OrderedBranchPacketData.graph,packets,edgeParent_ne_arm]

end ExactPath.ValleyPattern.WeightedSpine
