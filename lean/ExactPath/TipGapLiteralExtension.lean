import ExactPath.TipGapFiniteMoveCertificate

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
open RegularGap
universe u v

def sumRanks {V : Type u} (f : V → ℕ) (x : ℕ) : V ⊕ Fin 1 → ℕ :=
  Sum.elim f (fun _ => x)

abbrev Leaf (G : SimpleGraph V) (r : V) := bridgeGraph G (⊥ : SimpleGraph (Fin 1)) r 0
abbrev TwoLeaves (G : SimpleGraph V) (r : V) := Leaf (Leaf G r) (.inr 0)

/-- Two actual graceful one-slot insertions, with the intermediate order required
and all old vertex identities retained. -/
def HasSequential {V : Type u} (G : SimpleGraph V) (r : V) : Prop :=
  ∃ n, ∃ f : GracefulLabeling G n, ∃ h : Fin (n+2), ∃ t : Fin (n+3),
    ∃ F : GracefulLabeling (Leaf G r) (n+1), ∃ H : GracefulLabeling (TwoLeaves G r) (n+2),
      (∀ v, (F.label v).val = sumRanks (fun x => openRank h (f.label x)) h v) ∧
      (∀ v, (H.label v).val = sumRanks (fun x => openRank t (F.label x)) t v)

/-- Simultaneous insertion in adjacent final slots, with either orientation. -/
def HasAdjacent {V : Type u} (G : SimpleGraph V) (r : V) : Prop :=
  ∃ n, ∃ f : GracefulLabeling G n, ∃ x y : Fin (n+3), Nat.dist x.val y.val=1 ∧
    ∃ H : GracefulLabeling (TwoLeaves G r) (n+2),
      ∀ v, (H.label v).val = sumRanks (sumRanks (fun w => openTwo x y (f.label w)) x) y v

theorem HasSequential.transport {V : Type u} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (r : V) (h : HasSequential G r) :
    HasSequential H (e r) := by
  obtain ⟨n,f,a,b,F,J,hF,hJ⟩ := h
  let e1 := bridgeGraphCongr e (RelIso.refl (⊥ : SimpleGraph (Fin 1)).Adj) r 0
  let e2 := bridgeGraphCongr e1 (RelIso.refl (⊥ : SimpleGraph (Fin 1)).Adj) (.inr 0) 0
  refine ⟨n,f.pullback e.symm,a,b,F.pullback e1.symm,J.pullback e2.symm,?_,?_⟩
  · intro v
    cases v <;> simp [GracefulLabeling.pullback,e1,bridgeGraphCongr,sumRanks,hF] <;> rfl
  · intro v
    cases v <;> simp [GracefulLabeling.pullback,e1,e2,bridgeGraphCongr,sumRanks,hJ] <;> rfl

theorem HasAdjacent.transport {V : Type u} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (r : V) (h : HasAdjacent G r) :
    HasAdjacent H (e r) := by
  obtain ⟨n,f,x,y,hxy,J,hJ⟩ := h
  let e1 := bridgeGraphCongr e (RelIso.refl (⊥ : SimpleGraph (Fin 1)).Adj) r 0
  let e2 := bridgeGraphCongr e1 (RelIso.refl (⊥ : SimpleGraph (Fin 1)).Adj) (.inr 0) 0
  refine ⟨n,f.pullback e.symm,x,y,hxy,J.pullback e2.symm,?_⟩
  intro v
  rcases v with (v|v)|v <;>
    simp [GracefulLabeling.pullback,e1,e2,bridgeGraphCongr,sumRanks,hJ] <;> rfl

def secondAppendIso {n : ℕ} {p : ParentCode n} (hp : GoodParent p) (r : Fin (n+1)) :
    TwoLeaves (codeGraph p) r ≃g codeGraph (finalCode p r) :=
  (bridgeGraphCongr (appendGraphIso hp r)
    (RelIso.refl (⊥ : SimpleGraph (Fin 1)).Adj) (.inr 0) 0).trans
      (appendGraphIso (good_appendParent hp r) (Fin.last (n+1)))

@[simp] theorem secondAppendIso_old {n : ℕ} {p : ParentCode n} (hp : GoodParent p)
    (r : Fin (n+1)) (w : Fin (n+1) ⊕ Fin 1) :
    secondAppendIso hp r (.inl w) = (appendGraphIso hp r w).castSucc := rfl
@[simp] theorem secondAppendIso_new {n : ℕ} {p : ParentCode n} (hp : GoodParent p)
    (r : Fin (n+1)) : secondAppendIso hp r (.inr 0) = Fin.last (n+2) := rfl

theorem EncodedSequential.literal {n : ℕ} {p : ParentCode n} (hp : GoodParent p)
    (r : Fin (n+1)) (hh : EncodedSequential p r) : HasSequential (codeGraph p) r := by
  obtain ⟨f,h,t,F,H,hF,hH⟩ := hh
  refine ⟨n,f,h,t,F.pullback (appendGraphIso hp r),H.pullback (secondAppendIso hp r),?_,?_⟩
  · intro v
    cases v with
    | inl v =>
      change (F.label (appendGraphIso hp r (.inl v))).val = _
      rw [appendGraphIso_old,hF]
      simp [firstNat,sumRanks]
    | inr v =>
      fin_cases v
      change (F.label (appendGraphIso hp r (.inr 0))).val = _
      rw [appendGraphIso_new,hF]
      simp [firstNat,sumRanks]
  · intro v
    cases v with
    | inl v =>
      change (H.label (secondAppendIso hp r (.inl v))).val = _
      rw [secondAppendIso_old,hH,extend_old,← hF]
      rfl
    | inr v =>
      fin_cases v
      change (H.label (secondAppendIso hp r (.inr 0))).val = _
      rw [secondAppendIso_new,hH,extend_new]
      rfl

theorem EncodedAdjacent.literal {n : ℕ} {p : ParentCode n} (hp : GoodParent p)
    (r : Fin (n+1)) (hh : EncodedAdjacent p r) : HasAdjacent (codeGraph p) r := by
  obtain ⟨f,x,y,hxy,H,hH⟩ := hh
  refine ⟨n,f,x,y,hxy,H.pullback (secondAppendIso hp r),?_⟩
  intro v
  rcases v with (v|v)|v
  · change (H.label (secondAppendIso hp r (.inl (.inl v)))).val = _
    rw [secondAppendIso_old,appendGraphIso_old,hH]
    simp [jointNat,sumRanks]
  · fin_cases v
    change (H.label (secondAppendIso hp r (.inl (.inr 0)))).val = _
    rw [secondAppendIso_old,appendGraphIso_new,hH]
    simp [jointNat,sumRanks]
  · fin_cases v
    change (H.label (secondAppendIso hp r (.inr 0))).val = _
    rw [secondAppendIso_new,hH]
    simp [jointNat,sumRanks]

end ExactPath.TipGap.Finite
