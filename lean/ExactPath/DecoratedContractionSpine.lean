import ExactPath.DecoratedContractionSource

namespace ExactPath.DecoratedContraction
variable {I : Type} {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (length : {i : I // i≠root} → ℕ)

noncomputable def packetData : OrderedBranchPacketData :=
  OrderedBranchPacketData.ofRooted E (fun e => length e+1) (fun e => Nat.succ_pos (length e))

/-- Split each rooted packet into its original distal seed and its strictly
internal coordinates. Root and all child names are preserved. -/
noncomputable def spineVertexEquiv : SpineVertex length ≃ (packetData E length).Vertex := by
  classical
  exact {
    toFun := fun x => match x with
      | .inl x => if hi : x.1=root then none else some ⟨⟨x.1,hi⟩,Fin.last (length ⟨x.1,hi⟩)⟩
      | .inr x => some ⟨x.1,x.2.castSucc⟩
    invFun := fun x => match x with
      | none => .inl ⟨root,PUnit.unit⟩
      | some ⟨e,i⟩ => if hi : i.val=length e then .inl ⟨e.val,PUnit.unit⟩
        else .inr ⟨e,⟨i.val,by have := i.isLt; dsimp [packetData,OrderedBranchPacketData.ofRooted] at this; omega⟩⟩
    left_inv := by
      intro x
      cases x with
      | inl x =>
        rcases x with ⟨i,u⟩
        cases u
        by_cases hi : i=root <;> simp [hi]
      | inr x =>
        rcases x with ⟨e,i⟩
        have hi : i.val≠length e := by have := i.isLt; omega
        simp [hi]
    right_inv := by
      intro x
      cases x with
      | none => simp
      | some x =>
        rcases x with ⟨e,i⟩
        by_cases hi : i.val=length e
        · have he : i=Fin.last (length e) := Fin.ext hi
          subst i
          simp only [Fin.val_last,dite_true,dif_neg e.property]
          rfl
        · simp only [hi,dif_neg]
          rfl }

@[simp] theorem spineVertexEquiv_root : spineVertexEquiv E length (.inl ⟨root,PUnit.unit⟩)=none := by
  simp [spineVertexEquiv]

@[simp] theorem spineVertexEquiv_child (e : {i : I // i≠root}) :
    spineVertexEquiv E length (.inl ⟨e.val,PUnit.unit⟩)=some ⟨e,Fin.last (length e)⟩ := by
  simp [spineVertexEquiv,e.property]

@[simp] theorem spineVertexEquiv_internal (e : {i : I // i≠root}) (i : Fin (length e)) :
    spineVertexEquiv E length (.inr ⟨e,i⟩)=some ⟨e,i.castSucc⟩ := rfl

@[simp] theorem packet_parent_none (e : {i : I // i≠root}) :
    (packetData E length).parent e=none ↔ E.parent e.val=root := by
  classical
  simp [packetData,OrderedBranchPacketData.ofRooted]

@[simp] theorem packet_parent_some (e f : {i : I // i≠root}) :
    (packetData E length).parent e=some f ↔ E.parent e.val=f.val := by
  classical
  simp only [packetData,OrderedBranchPacketData.ofRooted]
  split_ifs with hp
  · simp only [Option.noConfusion,false_iff]
    intro he
    exact f.property (he.symm.trans hp)
  · simp only [Option.some.injEq,Subtype.ext_iff]

 theorem spine_old_new_adj (positive : ∀ e,0<length e) (i : I)
    (e : {i : I // i≠root}) (j : Fin (length e)) :
    (packetData E length).graph.Adj (spineVertexEquiv E length (.inl ⟨i,PUnit.unit⟩))
      (spineVertexEquiv E length (.inr ⟨e,j⟩)) ↔
      (spine E length).Adj (.inl ⟨i,PUnit.unit⟩) (.inr ⟨e,j⟩) := by
  classical
  rw [spineVertexEquiv_internal]
  by_cases hi : i=root
  · subst i
    rw [spineVertexEquiv_root]
    change ((packetData E length).parent e=none ∧ j.val=0) ↔ _
    rw [packet_parent_none]
    simp [spine,graph,e.property,Ne.symm e.property,eq_comm]
  · let f : {i : I // i≠root} := ⟨i,hi⟩
    rw [spineVertexEquiv_child E length f]
    change ((f=e ∧ (length f+1=j.val ∨ j.val+1=length f)) ∨
      ((packetData E length).parent e=some f ∧ length f+1=length f+1 ∧ j.val=0) ∨
      ((packetData E length).parent f=some e ∧ j.val+1=length e+1 ∧ length f=0)) ↔ _
    rw [packet_parent_some,packet_parent_some]
    have hj := j.isLt
    have hf := positive f
    have hfe : f=e ↔ i=e.val := by exact Subtype.ext_iff
    have hjn : j.val+1≠length e+1 := by omega
    simp only [spine,graph,Sigma.mk.inj_iff,heq_eq_eq,true_and,and_true]
    by_cases he : f=e
    · subst e
      have hne := parent_ne_child E f
      dsimp [f] at *
      simp only [hne,Ne.symm hne,false_and,and_false,false_or,or_false,true_and]
      omega
    · have hne : i≠e.val := fun h => he (hfe.mpr h)
      simp only [he,hne,hjn,false_and,and_false,false_or,and_true,true_and,or_false]
      exact and_congr eq_comm Iff.rfl

 theorem packet_no_old (positive : ∀ e,0<length e) (i j : I) :
    ¬(packetData E length).graph.Adj (spineVertexEquiv E length (.inl ⟨i,PUnit.unit⟩))
      (spineVertexEquiv E length (.inl ⟨j,PUnit.unit⟩)) := by
  classical
  by_cases hi : i=root <;> by_cases hj : j=root
  · subst i; subst j
    simp
  · subst i
    let f : {i : I // i≠root} := ⟨j,hj⟩
    rw [spineVertexEquiv_root,spineVertexEquiv_child E length f]
    change ¬(_ ∧ length f=0)
    have := positive f
    omega
  · subst j
    let e : {i : I // i≠root} := ⟨i,hi⟩
    rw [spineVertexEquiv_child E length e,spineVertexEquiv_root]
    change ¬(_ ∧ length e=0)
    have := positive e
    omega
  · let e : {i : I // i≠root} := ⟨i,hi⟩
    let f : {i : I // i≠root} := ⟨j,hj⟩
    rw [spineVertexEquiv_child E length e,spineVertexEquiv_child E length f]
    change ¬((e=f ∧ (length e+1=length f ∨ length f+1=length e)) ∨
      (_ ∧ _ ∧ length f=0) ∨ (_ ∧ _ ∧ length e=0))
    intro h
    have he := positive e
    have hf := positive f
    rcases h with ⟨h,hn⟩ | ⟨_,_,hz⟩ | ⟨_,_,hz⟩
    · rw [h] at hn; omega
    · omega
    · omega

/-- The singleton spine has the standard independent rooted-subdivision
representation, retaining every original and interior vertex. -/
noncomputable def spineIso (positive : ∀ e,0<length e) :
    spine E length ≃g (packetData E length).graph where
  toEquiv := spineVertexEquiv E length
  map_rel_iff' := by
    intro x y
    cases x with
    | inl x =>
      rcases x with ⟨i,u⟩; cases u
      cases y with
      | inl y =>
        rcases y with ⟨j,u⟩; cases u
        exact iff_of_false (packet_no_old E length positive i j) (spine_no_old E length positive _ _)
      | inr y =>
        rcases y with ⟨e,j⟩
        exact spine_old_new_adj E length positive i e j
    | inr x =>
      rcases x with ⟨e,i⟩
      cases y with
      | inl y =>
        rcases y with ⟨j,u⟩; cases u
        rw [(packetData E length).graph.adj_comm,(spine E length).adj_comm]
        exact spine_old_new_adj E length positive j e i
      | inr y =>
        rcases y with ⟨f,j⟩
        rw [spineVertexEquiv_internal,spineVertexEquiv_internal]
        change ((e=f ∧ (i.val+1=j.val ∨ j.val+1=i.val)) ∨
          (_ ∧ i.val+1=length e+1 ∧ j.val=0) ∨
          (_ ∧ j.val+1=length f+1 ∧ i.val=0)) ↔ _
        have hi := i.isLt
        have hj := j.isLt
        have hni : i.val+1≠length e+1 := by omega
        have hnj : j.val+1≠length f+1 := by omega
        simp only [hni,hnj,false_and,and_false,or_false]
        rfl

end ExactPath.DecoratedContraction
