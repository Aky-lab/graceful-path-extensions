import ExactPath.OrderedBranchRightSlack

/-! Exact finite ordered construction, including non-strict right-root branches. -/
noncomputable section
namespace ExactPath.OrderedBranchPacketData
attribute [local instance] Classical.propDecidable

 theorem sourceInitial_rightSlack (F : OrderedBranchPacketData) (w : F.E → ℕ)
    (hw : ∀ e,0<w e) (c : F.E) (hp : F.parent c=none)
    (hl : F.length c=2*w c-1) :
    ∃ f : AlphaIndexing (single (2*w c-1) (by have := hw c; omega)).graph (w c) (w c),
      classIndex (f.vertex none)=0 ∧
      ∀ p : Option (Fin 1), classDeficit
        (f.vertex ((single (2*w c-1) (by have := hw c; omega)).tip p)) +
        F.rightSlack c (p.map (SourceEmbedding.centralWidth F w hw c hp hl).edge) ≤
          F.nonancestorLoad w [c] (p.map (SourceEmbedding.centralWidth F w hw c hp hl).edge) := by
  obtain ⟨f,hin,hroot,hout⟩ := single_indexing (w c) (hw c)
  refine ⟨f,hin,?_⟩
  intro p
  cases p with
  | none =>
    change classDeficit (f.vertex none)+F.rightSlack c none≤F.nonancestorLoad w [c] none
    rw [hroot,nonancestorLoad_cons]
    simp [rightSlack,TipAncestor]
    have hh := hw c
    omega
  | some e =>
    change classDeficit (f.vertex ((single (2*w c-1) _).tip (some e)))+
      F.rightSlack c (some c)≤F.nonancestorLoad w [c] (some c)
    rw [hout]
    simp [rightSlack,TipAncestor,ancestor_self]

/-- Only edges outside the central root branch admit equality. The condition
is the exact literal source nonancestor-load test, with all graph labeling
and parent-port witnesses constructed internally. -/
theorem source_balanced_alpha_refined (F : OrderedBranchPacketData) (w : F.E → ℕ)
    (hw : ∀e, 0<w e) (c : F.E) (hc : F.parent c=none)
    (hcentral : F.length c=2*w c-1)
    (heven : ∀e, e≠c → F.length e=2*w e)
    (right left : List F.E) (nodup : (c::(right++left)).Nodup)
    (cover : ∀e, e=c ∨ e∈right ∨ e∈left)
    (hr : F.RightSideTests c w [c] right) (hl : F.SideTests w [] left) :
    ∃ f : AlphaLabeling F.graph (2*(w c+(right.map w).sum+(left.map w).sum)-1),
      f.cut = w c+(right.map w).sum+(left.map w).sum := by
  classical
  let D₀ := single (2*w c-1) (show 0<2*w c-1 by have := hw c; omega)
  let A₀ := SourceEmbedding.centralWidth F w hw c hc hcentral
  obtain ⟨f₀,hroot₀,hbound₀⟩ := sourceInitial_rightSlack F w hw c hc hcentral
  have hrange₀ (e) : e∈Set.range A₀.edge ↔ e=c :=
    SourceEmbedding.mem_range_centralWidth F w hw c hc hcentral e
  have hnot := (List.nodup_cons.mp nodup).1
  have hn := List.nodup_append.mp (List.nodup_cons.mp nodup).2
  have hneR (e) (he : e∈right) : e≠c := by
    intro h; subst e; exact hnot (List.mem_append.mpr (Or.inl he))
  have hneL (e) (he : e∈left) : e≠c := by
    intro h; subst e; exact hnot (List.mem_append.mpr (Or.inr he))
  have hfr : ∀e∈right, e∉Set.range A₀.edge := by
    intro e he h; exact hneR e he ((hrange₀ e).mp h)
  have hbr : SourceRightBound c w f₀ A₀ [c] := fun p _ => hbound₀ p
  have hknown₀ : ∀e∈[c], e∈Set.range A₀.edge := by
    intro e he
    apply (hrange₀ e).mpr
    simpa using he
  obtain ⟨Dᵣ,Aᵣ,fᵣ,_,hrangeᵣ,hrootᵣ⟩ := sourceRightSide c w f₀ A₀ [c] right hbr
    hknown₀ hfr hn.1 hneR (fun e _ => hw e) (fun e he => heven e (hneR e he)) hr
  have hroot : classIndex (fᵣ.vertex none)=0 := hrootᵣ.trans hroot₀
  have hbl : SourceBound false w fᵣ Aᵣ [] := by
    intro p hp
    have hpnone : p=none := by
      rcases hp with hp | ⟨e,he,_⟩
      · exact Option.map_eq_none_iff.mp hp
      · simp at he
    subst p
    change classIndex (fᵣ.vertex none) ≤ F.nonancestorLoad w [] none
    simp [hroot]
  have hfl : ∀e∈left, e∉Set.range Aᵣ.edge := by
    intro e he hh
    rcases (hrangeᵣ e).mp hh with h | h
    · exact hneL e he ((hrange₀ e).mp h)
    · exact hn.2.2 e h e he rfl
  obtain ⟨Dₗ,Aₗ,fₗ,_,hrangeₗ,_⟩ := sourceSide false w fᵣ Aᵣ [] left hbl
    (by simp) hfl hn.2.1 (fun e _ => hw e) (fun e he => heven e (hneL e he)) hl
  have onto : Function.Surjective Aₗ.edge := by
    intro e
    apply (hrangeₗ e).mpr
    rcases cover e with h | h | h
    · exact Or.inl ((hrangeᵣ e).mpr (Or.inl ((hrange₀ e).mpr h)))
    · exact Or.inl ((hrangeᵣ e).mpr (Or.inr h))
    · exact Or.inr h
  let f := orderedBranchIndexPullback (Aₗ.naming onto).graphIso.symm fₗ
  have hedges : 2*(w c+(right.map w).sum+(left.map w).sum)-1 =
      (w c+(right.map w).sum+(left.map w).sum)+
      (w c+(right.map w).sum+(left.map w).sum)-1 := by omega
  rw [hedges]
  exact ⟨f.toAlphaLabeling,rfl⟩


 theorem rightWidth_iff (F : OrderedBranchPacketData) (c e : F.E)
    (w : F.E → ℕ) (past : List F.E) :
    F.nonancestorLoad w past (some e)<w e+F.rightSlack c (some e) ↔
      (if F.Ancestor c e then F.nonancestorLoad w past (some e)<w e
       else F.nonancestorLoad w past (some e)≤w e) := by
  unfold rightSlack
  by_cases h : F.Ancestor c e <;> simp [TipAncestor,h]

end ExactPath.OrderedBranchPacketData

namespace ExactPath

/-- Actual finite-tree wrapper for the weak right-root-branch refinement. -/
theorem orderedBranchActualSource_balanced_alpha_refined {V : Type} [Fintype V]
    (G : SimpleGraph V) (r : V) (hG : G.IsTree)
    (length : {v : V // v≠r} → ℕ) (positive : ∀e, 0<length e)
    (w : {v : V // v≠r} → ℕ) (hw : ∀e, 0<w e)
    (c : {v : V // v≠r})
    (hc : (orderedBranchActualSource G r hG length positive).parent c=none)
    (hcentral : length c=2*w c-1) (heven : ∀e, e≠c → length e=2*w e)
    (right left : List {v : V // v≠r}) (nodup : (c::(right++left)).Nodup)
    (cover : ∀e, e=c ∨ e∈right ∨ e∈left)
    (hr : (orderedBranchActualSource G r hG length positive).RightSideTests c w [c] right)
    (hl : (orderedBranchActualSource G r hG length positive).SideTests w [] left) :
    ∃ f : AlphaLabeling (orderedBranchActualSource G r hG length positive).graph
      (2*(w c+(right.map w).sum+(left.map w).sum)-1),
      f.cut = w c+(right.map w).sum+(left.map w).sum :=
  OrderedBranchPacketData.source_balanced_alpha_refined (orderedBranchActualSource G r hG length positive)
    w hw c hc hcentral heven right left nodup cover hr hl


end ExactPath
