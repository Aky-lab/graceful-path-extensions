import ExactPath.TipGapFiniteInsertion

namespace ExactPath.TipGap.Finite
open RegularGap

structure MoveCertificate (n : ℕ) where
  ranks : Fin (n+1) → Fin (n+1)
  sequential : Bool
  first : ℕ
  second : ℕ

def MoveCertificate.Valid {n : ℕ} (p : ParentCode n) (r : Fin (n+1))
    (w : MoveCertificate n) : Prop :=
  Function.Injective w.ranks ∧ (codeLengths p (fun v => (w.ranks v).val)).Nodup ∧
    if w.sequential then
      w.first < n+2 ∧ w.second < n+3 ∧
      (firstInventory p r w.ranks w.first).Nodup ∧
      (finalInventory p r w.ranks (fun v => openRank w.second (openRank w.first v))
        (openRank w.second w.first) w.second).Nodup
    else
      w.first < n+3 ∧ w.second < n+3 ∧ Nat.dist w.first w.second = 1 ∧
      (finalInventory p r w.ranks (openTwo w.first w.second) w.first w.second).Nodup
instance {n : ℕ} (p : ParentCode n) (r : Fin (n+1)) (w : MoveCertificate n) :
    Decidable (w.Valid p r) := by unfold MoveCertificate.Valid; infer_instance

def EncodedSequential {n : ℕ} (p : ParentCode n) (r : Fin (n+1)) : Prop :=
  ∃ f : GracefulLabeling (codeGraph p) n, ∃ h : Fin (n+2), ∃ t : Fin (n+3),
    ∃ F : GracefulLabeling (codeGraph (appendParent p r)) (n+1),
      ∃ H : GracefulLabeling (codeGraph (finalCode p r)) (n+2),
        (∀ v, (F.label v).val = firstNat f.label h v) ∧
        (∀ v, (H.label v).val = extend (fun w => openRank t (firstNat f.label h w)) t v)

def EncodedAdjacent {n : ℕ} (p : ParentCode n) (r : Fin (n+1)) : Prop :=
  ∃ f : GracefulLabeling (codeGraph p) n, ∃ x y : Fin (n+3),
    Nat.dist x.val y.val = 1 ∧
      ∃ H : GracefulLabeling (codeGraph (finalCode p r)) (n+2),
        ∀ v, (H.label v).val = jointNat f.label x y v

/-- Each computational witness supplies actual initial, intermediate (when
needed), and final graceful labelings on the encoded graph itself. -/
theorem MoveCertificate.sound {n : ℕ} {p : ParentCode n} (hp : GoodParent p)
    (r : Fin (n+1)) (w : MoveCertificate n) (hw : w.Valid p r) :
    if w.sequential then EncodedSequential p r else EncodedAdjacent p r := by
  classical
  let e : Fin (n+1) ≃ Fin (n+1) := Equiv.ofBijective w.ranks
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hw.1,rfl⟩)
  obtain ⟨f,hf⟩ := (codeLengths_iff_graceful hp e).mp hw.2.1
  have hlabel : f.label = e := hf
  have hvalid := hw.2.2
  split_ifs at hvalid ⊢ with h
  · obtain ⟨ha,hb,hF,hH⟩ := hvalid
    let a : Fin (n+2) := ⟨w.first,ha⟩
    let b : Fin (n+3) := ⟨w.second,hb⟩
    refine ⟨f,a,b,?_⟩
    apply (sequential_iff_graceful hp r f.label a b).mp
    rw [hlabel]
    exact ⟨hF,hH⟩
  · obtain ⟨ha,hb,hd,hH⟩ := hvalid
    let a : Fin (n+3) := ⟨w.first,ha⟩
    let b : Fin (n+3) := ⟨w.second,hb⟩
    have hab : a ≠ b := by
      intro h
      have he := congrArg Fin.val h
      dsimp [a,b] at he
      rw [he] at hd
      simp at hd
    refine ⟨f,a,b,hd,?_⟩
    apply (joint_iff_graceful hp r f.label a b hab).mp
    rw [hlabel]
    exact hH

end ExactPath.TipGap.Finite
