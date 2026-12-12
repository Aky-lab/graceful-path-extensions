import ExactPath.TipGapFiniteGraphIso

namespace ExactPath.TipGap.Finite
open RegularGap

def extend {n : ℕ} (f : Fin n → ℕ) (x : ℕ) : Fin (n+1) → ℕ := Fin.lastCases x f
@[simp] theorem extend_old {n : ℕ} (f : Fin n → ℕ) (x : ℕ) (i : Fin n) :
    extend f x i.castSucc = f i := by simp [extend]
@[simp] theorem extend_new {n : ℕ} (f : Fin n → ℕ) (x : ℕ) :
    extend f x (Fin.last n) = x := by simp [extend]

theorem extend_injective {n : ℕ} {f : Fin n → ℕ} (hf : Function.Injective f)
    (x : ℕ) (hne : ∀ v, f v ≠ x) : Function.Injective (extend f x) := by
  intro i j
  refine Fin.lastCases ?_ (fun a => ?_) i <;>
    refine Fin.lastCases ?_ (fun b => ?_) j
  · intro _; rfl
  · intro h
    exact False.elim (hne b (by simpa using h.symm))
  · intro h
    exact False.elim (hne a (by simpa using h))
  · intro h
    exact congrArg Fin.castSucc (hf (by simpa using h))

theorem codeLengths_append {n : ℕ} (p : ParentCode n) (r : Fin (n+1))
    (f : Fin (n+2) → ℕ) :
    codeLengths (appendParent p r) f =
      codeLengths p (fun v => f v.castSucc) ++
        [Nat.dist (f r.castSucc) (f (Fin.last (n+1)))] := by
  unfold codeLengths
  rw [List.ofFn_succ_last]
  simp [-Fin.castSucc_succ,Fin.succ_castSucc]

def firstNat {n : ℕ} (f : Fin (n+1) → Fin (n+1)) (h : ℕ) : Fin (n+2) → ℕ :=
  extend (fun v => openRank h (f v)) h

def jointNat {n : ℕ} (f : Fin (n+1) → Fin (n+1)) (x y : ℕ) : Fin (n+3) → ℕ :=
  extend (extend (fun v => openTwo x y (f v)) x) y

def firstInventory {n : ℕ} (p : ParentCode n) (r : Fin (n+1))
    (f : Fin (n+1) → Fin (n+1)) (h : ℕ) : List ℕ :=
  codeLengths p (fun v => openRank h (f v)) ++ [Nat.dist (openRank h (f r)) h]

def finalInventory {n : ℕ} (p : ParentCode n) (r : Fin (n+1))
    (f : Fin (n+1) → Fin (n+1)) (φ : ℕ → ℕ) (x y : ℕ) : List ℕ :=
  codeLengths p (fun v => φ (f v)) ++ [Nat.dist (φ (f r)) x,Nat.dist x y]

def finalCode {n : ℕ} (p : ParentCode n) (r : Fin (n+1)) : ParentCode (n+2) :=
  appendParent (appendParent p r) (Fin.last (n+1))

theorem good_finalCode {n : ℕ} {p : ParentCode n} (hp : GoodParent p) (r : Fin (n+1)) :
    GoodParent (finalCode p r) := good_appendParent (good_appendParent hp r) _

theorem first_inventory {n : ℕ} (p : ParentCode n) (r : Fin (n+1))
    (f : Fin (n+1) → Fin (n+1)) (h : ℕ) :
    codeLengths (appendParent p r) (firstNat f h) = firstInventory p r f h := by
  rw [codeLengths_append]
  simp only [firstNat,extend_old,extend_new,firstInventory]

theorem joint_inventory {n : ℕ} (p : ParentCode n) (r : Fin (n+1))
    (f : Fin (n+1) → Fin (n+1)) (x y : ℕ) :
    codeLengths (finalCode p r) (jointNat f x y) =
      finalInventory p r f (openTwo x y) x y := by
  rw [finalCode,codeLengths_append,codeLengths_append]
  simp only [jointNat,extend_old,extend_new,finalInventory,List.append_assoc,List.cons_append,List.nil_append]

theorem sequential_inventory {n : ℕ} (p : ParentCode n) (r : Fin (n+1))
    (f : Fin (n+1) → Fin (n+1)) (h t : ℕ) :
    codeLengths (finalCode p r) (extend (fun v => openRank t (firstNat f h v)) t) =
      finalInventory p r f (fun v => openRank t (openRank h v)) (openRank t h) t := by
  rw [finalCode,codeLengths_append,codeLengths_append]
  simp only [firstNat,extend_old,extend_new,finalInventory,List.append_assoc,List.cons_append,List.nil_append]

noncomputable def boundedEquiv {n : ℕ} (f : Fin n → ℕ) (hb : ∀ v, f v < n)
    (hi : Function.Injective f) : Fin n ≃ Fin n :=
  Equiv.ofBijective (fun v => ⟨f v,hb v⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun x y h => hi (congrArg Fin.val h),rfl⟩)

noncomputable def firstEquiv {n : ℕ} (f : Fin (n+1) ≃ Fin (n+1)) (h : Fin (n+2)) :
    Fin (n+2) ≃ Fin (n+2) :=
  boundedEquiv (firstNat f h) (by
    intro v
    refine Fin.lastCases ?_ (fun i => ?_) v
    · simpa only [firstNat,extend_new] using h.isLt
    · simp only [firstNat,extend_old]
      change openRank h (f i) < n+2
      have := (f i).isLt
      unfold openRank
      split_ifs <;> omega)
    (extend_injective ((openRank_injective h).comp
      (Fin.val_injective.comp f.injective)) h (fun v => openRank_ne h (f v)))

noncomputable def jointEquiv {n : ℕ} (f : Fin (n+1) ≃ Fin (n+1))
    (x y : Fin (n+3)) (hxy : x ≠ y) : Fin (n+3) ≃ Fin (n+3) := by
  have hval : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  apply boundedEquiv (jointNat f x y)
  · intro v
    refine Fin.lastCases ?_ (fun j => ?_) v
    · simpa only [jointNat,extend_new] using y.isLt
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [jointNat,extend_old,extend_new] using x.isLt
      · simp only [jointNat,extend_old]
        change openTwo x y (f i) < n+3
        have := (f i).isLt
        unfold openTwo openRank
        split_ifs <;> omega
  · apply extend_injective
    · apply extend_injective
      · exact (openTwo_injective x y).comp (Fin.val_injective.comp f.injective)
      · exact fun v => (openTwo_avoids hval (f v)).1
    · intro v
      refine Fin.lastCases ?_ (fun i => ?_) v
      · simpa only [extend_new] using hval
      · simpa only [extend_old] using (openTwo_avoids hval (f i)).2

theorem first_iff_graceful {n : ℕ} {p : ParentCode n} (hp : GoodParent p)
    (r : Fin (n+1)) (f : Fin (n+1) ≃ Fin (n+1)) (h : Fin (n+2)) :
    (firstInventory p r f h).Nodup ↔
      ∃ F : GracefulLabeling (codeGraph (appendParent p r)) (n+1),
        ∀ v, (F.label v).val = firstNat f h v := by
  constructor
  · intro hh
    obtain ⟨F,hF⟩ := (codeLengths_iff_graceful (good_appendParent hp r) (firstEquiv f h)).mp
      (by change (codeLengths (appendParent p r) (firstNat f h)).Nodup
          rw [first_inventory]; exact hh)
    exact ⟨F,by intro v; rw [hF]; rfl⟩
  · rintro ⟨F,hF⟩
    have hh := codeLengths_graceful (good_appendParent hp r) F
    simpa only [hF,first_inventory] using hh

theorem joint_iff_graceful {n : ℕ} {p : ParentCode n} (hp : GoodParent p)
    (r : Fin (n+1)) (f : Fin (n+1) ≃ Fin (n+1)) (x y : Fin (n+3)) (hxy : x ≠ y) :
    (finalInventory p r f (openTwo x y) x y).Nodup ↔
      ∃ F : GracefulLabeling (codeGraph (finalCode p r)) (n+2),
        ∀ v, (F.label v).val = jointNat f x y v := by
  constructor
  · intro hh
    obtain ⟨F,hF⟩ := (codeLengths_iff_graceful (good_finalCode hp r) (jointEquiv f x y hxy)).mp
      (by change (codeLengths (finalCode p r) (jointNat f x y)).Nodup
          rw [joint_inventory]; exact hh)
    exact ⟨F,by intro v; rw [hF]; rfl⟩
  · rintro ⟨F,hF⟩
    have hh := codeLengths_graceful (good_finalCode hp r) F
    simpa only [hF,joint_inventory] using hh

theorem sequential_iff_graceful {n : ℕ} {p : ParentCode n} (hp : GoodParent p)
    (r : Fin (n+1)) (f : Fin (n+1) ≃ Fin (n+1)) (h : Fin (n+2)) (t : Fin (n+3)) :
    ((firstInventory p r f h).Nodup ∧
      (finalInventory p r f (fun v => openRank t (openRank h v)) (openRank t h) t).Nodup) ↔
      ∃ F : GracefulLabeling (codeGraph (appendParent p r)) (n+1),
        ∃ H : GracefulLabeling (codeGraph (finalCode p r)) (n+2),
          (∀ v, (F.label v).val = firstNat f h v) ∧
          (∀ v, (H.label v).val = extend (fun w => openRank t (firstNat f h w)) t v) := by
  constructor
  · rintro ⟨hF,hH⟩
    obtain ⟨F,hf⟩ := (first_iff_graceful hp r f h).mp hF
    obtain ⟨H,hh⟩ := (first_iff_graceful (good_appendParent hp r) (Fin.last (n+1)) F.label t).mp (by
      rw [← first_inventory]
      have eq : firstNat F.label t = extend (fun w => openRank t (firstNat f h w)) t := by
        funext v
        refine Fin.lastCases ?_ (fun w => ?_) v <;> simp [firstNat,hf]
      rw [eq]
      change (codeLengths (finalCode p r) _).Nodup
      rw [sequential_inventory]
      exact hH)
    refine ⟨F,H,hf,?_⟩
    intro v
    rw [hh]
    refine Fin.lastCases ?_ (fun w => ?_) v <;> simp [firstNat,hf]
  · rintro ⟨F,H,hf,hh⟩
    refine ⟨(first_iff_graceful hp r f h).mpr ⟨F,hf⟩,?_⟩
    have hH := codeLengths_graceful (good_finalCode hp r) H
    simpa only [hh,sequential_inventory] using hH

end ExactPath.TipGap.Finite
