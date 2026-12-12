import ExactPath.DiscrepancyPortOrder
import ExactPath.DiscrepancyPortBoundary
import Mathlib.Data.List.OfFn
import ExactPath.StarConnectorTransportReindex
import Mathlib.GroupTheory.Perm.Fin

namespace ExactPath.Discrepancy
open ExactPath.NestedPacket

def permutedLeft {h : ℕ} (marked other : Fin (h+1) → ℕ)
    (side : Fin (h+1) → Bool) (e : Fin (h+1) ≃ Fin (h+1)) (i : Fin (h+1)) : ℕ :=
  if i.val=0 then marked (e i)
  else if tipLow i.val (side (e i)) then marked (e i) else other (e i)

def permutedRight {h : ℕ} (marked other : Fin (h+1) → ℕ)
    (side : Fin (h+1) → Bool) (e : Fin (h+1) ≃ Fin (h+1)) (i : Fin (h+1)) : ℕ :=
  if i.val=0 then other (e i)
  else if tipLow i.val (side (e i)) then other (e i) else marked (e i)

theorem ofFn_cast {α : Type*} {m n : ℕ} (hn : m=n) (f : Fin n → α) :
    List.ofFn (fun i : Fin m => f (Fin.cast hn i))=List.ofFn f := by
  subst n
  rfl

theorem vacancy_eq_of_map_eq {α β : Type*} (f : α → ℝ) (g : β → ℝ)
    {l : List α} {r : List β} (hh : l.map f=r.map g) (t : ℕ) :
    vacancy f l t=vacancy g r t := by
  have hn := congrArg List.length hh
  simp only [List.length_map] at hn
  unfold vacancy
  rw [List.map_drop,List.map_drop,hn,hh]

/-- The discrepancy theorem constructs a root-fixing piece permutation whose
fixed natural band widths satisfy all actual port-boundary inequalities. -/
theorem exists_permuted_boundaries {h : ℕ} (marked other : Fin (h+1) → ℕ)
    (side : Fin (h+1) → Bool) (lo hi c : ℝ)
    (hlo : ∀ i,lo≤((marked i : ℝ)+(other i : ℝ))/2)
    (hhi : ∀ i,((marked i : ℝ)+(other i : ℝ))/2≤hi)
    (hc : 0≤c)
    (hroot : |((marked 0 : ℝ)-(other 0 : ℝ))/2|≤c)
    (herr : ∀ i : Fin h,|markedError (marked i.succ) (other i.succ) (side i.succ)|≤c/2) :
    ∃ e : Fin (h+1) ≃ Fin (h+1), e 0=0 ∧
      ∀ (i : Fin h) (parentLow : Bool),
        let a := permutedLeft marked other side e
        let b := permutedRight marked other side e
        let B := portBoundary a b i parentLow
        let d := innerOrder (fun j => a j+b j) (physicalVacancyAssignment h i).castSucc
        B≤d+boundaryAllowance (hi-lo) c ∧ d≤B+boundaryAllowance (hi-lo) c := by
  classical
  let w := fun i : Fin (h+1) => ((marked i : ℝ)+(other i : ℝ))/2
  let g := fun i : Fin (h+1) => markedError (marked i) (other i) (side i)
  let e₀ := ((marked 0 : ℝ)-(other 0 : ℝ))/2
  obtain ⟨μ,q,hμlo,hμhi,hperm,hhead,⟨ps,r,hr,hq⟩,hp,ht,he,hb⟩ :=
    exists_connector_order w g 0 (List.ofFn Fin.succ) lo hi c e₀
      (fun i _ => hlo i) (fun i _ => hhi i) hc hroot
      (by intro x hx; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx; exact herr i)
  have henum : (0 : Fin (h+1))::List.ofFn Fin.succ=List.ofFn id := by
    rw [List.ofFn_succ]
    rfl
  rw [henum] at hperm
  have hlen : q.length=h+1 := by simpa using hperm.length_eq
  have hn : (q.map Prod.fst).Nodup := hperm.nodup_iff.mpr (List.nodup_ofFn.mpr Function.injective_id)
  have hall : ∀ x : Fin (h+1),x∈q.map Prod.fst := by
    intro x
    apply hperm.mem_iff.mpr
    exact List.mem_ofFn.mpr ⟨x,rfl⟩
  let eqv := depthPieceEquiv q hn hall
  let e : Fin (h+1) ≃ Fin (h+1) := (finCongr hlen.symm).trans eqv
  let idx : Fin (h+1) → Fin q.length := Fin.cast hlen.symm
  have hid : ∀ i,e i=depthPiece q (idx i) := by intro i; exact depthPieceEquiv_apply q hn hall _
  have he0 : e 0=0 := by
    rw [hid]
    obtain ⟨tail,hqt⟩ := List.head?_eq_some_iff.mp hhead
    subst q
    simp [depthPiece,idx,signedPieces]
  let a := permutedLeft marked other side e
  let b := permutedRight marked other side e
  have ha : ∀ i,a i=orderedLeft marked other side q (idx i) := by
    intro i
    simp only [a,permutedLeft,orderedLeft,hid,idx,Fin.val_cast]
  have hb' : ∀ i,b i=orderedRight marked other side q (idx i) := by
    intro i
    simp only [b,permutedRight,orderedRight,hid,idx,Fin.val_cast]
  have hphys : (physicalWidths a b).map (fun n : ℕ => (n : ℝ))=
      physicalBlocks (fun p : Fin (h+1) × ℝ => w p.1) Prod.snd q := by
    have hf := signed_order_physical marked other side 0 ps r hr
    change _=physicalBlocks (fun p : Fin (h+1) × ℝ => w p.1) Prod.snd
      (signedPieces 0 e₀ g ps r) at hf
    rw [← hq] at hf
    rw [← hf]
    unfold physicalWidths
    congr 1
    congr 1
    · have hfun : a=(fun i => orderedLeft marked other side q (Fin.cast hlen.symm i)) := funext ha
      rw [hfun,ofFn_cast]
    · have hfun : b=(fun i => orderedRight marked other side q (Fin.cast hlen.symm i)) := funext hb'
      rw [hfun,ofFn_cast]
  have hsum : ∀ i,a i+b i=marked (e i)+other (e i) := by
    intro i
    dsimp [a,b,permutedLeft,permutedRight]
    split_ifs <;> omega
  have hweights : q.map (fun p : Fin (h+1) × ℝ => w p.1)=
      (List.ofFn id).map (fun i : Fin (h+1) => ((a i+b i : ℕ) : ℝ)/2) := by
    have hlist : List.ofFn (fun i : Fin (h+1) => q.get (idx i))=q := by
      rw [show (fun i : Fin (h+1) => q.get (idx i))=
        (fun i => q.get (Fin.cast hlen.symm i)) from rfl,ofFn_cast,List.ofFn_get]
    conv_lhs => rw [← hlist]
    simp only [List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    change w (depthPiece q (idx i))=(_ : ℝ)/2
    rw [← hid,hsum]
    simp [w]
  refine ⟨e,he0,?_⟩
  intro i parentLow
  apply portBoundary_bounds_of_physical a b (boundaryAllowance (hi-lo) c) _ i parentLow
  intro t
  have hh := hb (t.val+1) (by rw [hlen]; have := t.isLt; omega)
  have hv := vacancy_eq_of_map_eq _ _ hweights (t.val+1)
  rw [hv,← hphys] at hh
  rw [real_prefix_nat,← List.map_reverse,real_prefix_nat] at hh
  exact hh

theorem exists_packetIndexPerm {h : ℕ} (e : Equiv.Perm (Fin (h+1))) (he : e 0=0) :
    ∃ p : Equiv.Perm (Fin h),packetIndexPerm p=e := by
  obtain ⟨⟨j,p⟩,rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective e
  have hj : j=0 := by simpa using he
  subst j
  refine ⟨p,?_⟩
  ext i
  induction i using Fin.cases with
  | zero => simp
  | succ i => simp

/-- Arm-indexed version used to reindex seed families and transport the packet
back to its original named arms. -/
theorem exists_arm_permuted_boundaries {h : ℕ} (marked other : Fin (h+1) → ℕ)
    (side : Fin (h+1) → Bool) (lo hi c : ℝ)
    (hlo : ∀ i,lo≤((marked i : ℝ)+(other i : ℝ))/2)
    (hhi : ∀ i,((marked i : ℝ)+(other i : ℝ))/2≤hi)
    (hc : 0≤c)
    (hroot : |((marked 0 : ℝ)-(other 0 : ℝ))/2|≤c)
    (herr : ∀ i : Fin h,|markedError (marked i.succ) (other i.succ) (side i.succ)|≤c/2) :
    ∃ e : Equiv.Perm (Fin h),
      ∀ (i : Fin h) (parentLow : Bool),
        let a := permutedLeft marked other side (packetIndexPerm e)
        let b := permutedRight marked other side (packetIndexPerm e)
        let B := portBoundary a b i parentLow
        let d := innerOrder (fun j => a j+b j) (physicalVacancyAssignment h i).castSucc
        B≤d+boundaryAllowance (hi-lo) c ∧ d≤B+boundaryAllowance (hi-lo) c := by
  obtain ⟨e,he,hb⟩ := exists_permuted_boundaries marked other side lo hi c hlo hhi hc hroot herr
  obtain ⟨p,rfl⟩ := exists_packetIndexPerm e he
  exact ⟨p,hb⟩

end ExactPath.Discrepancy
