import ExactPath.ValleyWeightedSpineCore
import ExactPath.OrderedBranchRelabel

namespace ExactPath.ValleyPattern.WeightedSpine
variable (n : ℕ) (A : Type) (attach : A → Fin (n+1))

abbrev EdgeNames := Fin n ⊕ A

noncomputable def edgeNames : EdgeNames n A ≃
    {v : CoreVertex n A // v≠.inl (Fin.last n)} where
  toFun
    | .inl i => ⟨.inl i.castSucc,by simp only [ne_eq,Sum.inl.injEq,Fin.ext_iff,Fin.val_last,Fin.val_castSucc]; have := i.isLt; omega⟩
    | .inr a => ⟨.inr a,by simp⟩
  invFun v := match v with
    | ⟨.inl i,hi⟩ => .inl ⟨i.val,by have := i.isLt; simp only [ne_eq,Sum.inl.injEq,Fin.ext_iff,Fin.val_last] at hi; omega⟩
    | ⟨.inr a,_⟩ => .inr a
  left_inv := by intro e; cases e <;> rfl
  right_inv := by rintro ⟨v,hv⟩; cases v <;> rfl

noncomputable def edgeParent : EdgeNames n A → Option (EdgeNames n A)
  | .inl i => if h : i.val+1<n then some (.inl ⟨i.val+1,h⟩) else none
  | .inr a => if h : (attach a).val<n then some (.inl ⟨(attach a).val,h⟩) else none

noncomputable def packets (L : Fin n → ℕ) (S : A → ℕ)
    (hL : ∀i,0<L i) (hS : ∀a,0<S a) : OrderedBranchPacketData where
  E := EdgeNames n A
  length := Sum.elim L S
  positive e := by cases e with
    | inl i => exact hL i
    | inr a => exact hS a
  parent := edgeParent n A attach
  parent_ne e := by
    cases e with
    | inl i => simp only [edgeParent]; split_ifs <;> simp [Fin.ext_iff]
    | inr a => simp only [edgeParent]; split_ifs <;> simp

 theorem edgeNames_parent [Fintype A] (e : EdgeNames n A) :
    ((edgeParent n A attach e).map (edgeNames n A)) =
      (OrderedBranchPacketData.ofRooted (encoding n A attach) (fun _=>1)
        (fun _=>Nat.zero_lt_one)).parent (edgeNames n A e) := by
  classical
  cases e with
  | inl i =>
    have hi := i.isLt
    simp only [edgeParent,edgeNames,Equiv.coe_fn_mk,OrderedBranchPacketData.ofRooted,encoding,parent]
    simp only [Fin.val_castSucc, dif_pos hi]
    split_ifs <;> simp_all [Option.some.injEq,Subtype.ext_iff,Sum.inl.injEq,Fin.ext_iff,Fin.val_castSucc,Fin.val_last] <;> try omega
    all_goals
      apply_assumption
      congr 1
      apply Fin.ext
      simp only [Fin.val_last]
      omega
  | inr a =>
    have ha := (attach a).isLt
    simp only [edgeParent,edgeNames,Equiv.coe_fn_mk,OrderedBranchPacketData.ofRooted,encoding,parent]
    split_ifs <;> simp_all [Option.some.injEq,Subtype.ext_iff,Sum.inl.injEq,Fin.ext_iff,Fin.val_castSucc,Fin.val_last] <;> try omega
    all_goals
      apply_assumption
      congr 1
      apply Fin.ext
      simp only [Fin.val_last]
      omega

noncomputable def naming [Fintype A] (L : Fin n → ℕ) (S : A → ℕ)
    (hL : ∀i,0<L i) (hS : ∀a,0<S a) :
    OrderedBranchPacketData.Naming (packets n A attach L S hL hS)
      (OrderedBranchPacketData.ofRooted (encoding n A attach)
        (fun e=>Sum.elim L S ((edgeNames n A).symm e))
        (fun e=>by cases h : (edgeNames n A).symm e with
          | inl i => simpa only [h,Sum.elim_inl] using hL i
          | inr a => simpa only [h,Sum.elim_inr] using hS a)) where
  edge := edgeNames n A
  length_eq e := by
    change Sum.elim L S e=Sum.elim L S ((edgeNames n A).symm (edgeNames n A e))
    rw [Equiv.symm_apply_apply]
  parent_eq e := edgeNames_parent n A attach e

end ExactPath.ValleyPattern.WeightedSpine
