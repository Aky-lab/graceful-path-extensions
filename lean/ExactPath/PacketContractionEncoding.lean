import ExactPath.PacketContraction

namespace ExactPath.PacketContraction.Skeleton

/-- Literal encoding of the skeleton's existing parent map. The rank separates
finite groups and their consecutive positions, rather than selecting a new root orientation. -/
noncomputable def encoding (S : Skeleton) [Fintype S.Group]
    (n : S.Group → ℕ) (hn : ∀ e,0<n e) (c : S.Group)
    (hc : ∀ e,S.parent e=none ↔ e=c) (rank : S.Group → ℕ)
    (hinj : Function.Injective rank) (hroot : rank c=0)
    (hrank : ∀ e f b,S.parent e=some (f,b) → rank f<rank e) :
    RootedEdgeEncoding (S.quotient n) ⟨c,⟨0,hn c⟩⟩ := by
  classical
  let M := Finset.univ.sup n+1
  have hM (e : S.Group) : n e<M :=
    Nat.lt_succ_of_le (Finset.le_sup (f:=n) (Finset.mem_univ e))
  have hMp : 0<M := by dsimp [M]; omega
  refine ⟨S.vertexParent n hn,(fun x => rank x.1*M+x.2.val),?_,?_,?_,?_,?_⟩
  · intro x y h
    have hx : x.2.val<M := lt_trans x.2.isLt (hM x.1)
    have hy : y.2.val<M := lt_trans y.2.isLt (hM y.1)
    have hd := congrArg (fun z : ℕ => z/M) h
    have hm := congrArg (fun z : ℕ => z%M) h
    simp only [Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_eq_of_lt hx,
      Nat.mod_eq_of_lt hy] at hm
    have hd' : rank x.1=rank y.1 := by
      simpa only [Nat.mul_comm _ M,Nat.mul_add_div hMp,Nat.div_eq_of_lt hx,
        Nat.div_eq_of_lt hy,Nat.add_zero] using hd
    exact (sigmaFin_eq_iff _ _).mpr ⟨hinj hd',hm⟩
  · simp only [hroot,Nat.zero_mul,Nat.add_zero]
  · simp [vertexParent,(hc c).mpr rfl]
  · rintro ⟨e, i⟩ hx
    by_cases hi : i.val = 0
    · cases hp : S.parent e with
      | none =>
        have he := (hc e).mp hp
        apply False.elim
        apply hx
        exact (sigmaFin_eq_iff _ _).mpr ⟨he, hi⟩
      | some p =>
        rcases p with ⟨f, b⟩
        have hr := hrank e f b hp
        have hmul := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hr)
        have hf := hM f
        have hv : S.vertexParent n hn ⟨e, i⟩ = S.endpoint n hn f b := by
          simp [vertexParent, hi, hp]
        change rank (S.vertexParent n hn ⟨e, i⟩).1 * M +
          (S.vertexParent n hn ⟨e, i⟩).2.val < rank e * M + i.val
        rw [hv]
        cases b <;> simp only [endpoint, Bool.false_eq_true, ↓reduceIte]
        all_goals simp only [Nat.succ_mul] at hmul
        all_goals omega
    · have hv : S.vertexParent n hn ⟨e, i⟩ =
          ⟨e, ⟨i.val - 1, by have := i.isLt; omega⟩⟩ := by
        simp [vertexParent, hi]
      change rank (S.vertexParent n hn ⟨e, i⟩).1 * M +
        (S.vertexParent n hn ⟨e, i⟩).2.val < rank e * M + i.val
      rw [hv]
      simp only
      omega
  · exact S.vertexParent_adj n hn c hc

@[simp] theorem encoding_parent (S : Skeleton) [Fintype S.Group]
    (n : S.Group → ℕ) (hn : ∀ e,0<n e) (c : S.Group)
    (hc : ∀ e,S.parent e=none ↔ e=c) (rank : S.Group → ℕ)
    (hinj : Function.Injective rank) (hroot : rank c=0)
    (hrank : ∀ e f b,S.parent e=some (f,b) → rank f<rank e) :
    (S.encoding n hn c hc rank hinj hroot hrank).parent=S.vertexParent n hn := rfl

end ExactPath.PacketContraction.Skeleton

namespace ExactPath.PacketContraction

/-- Central absorption keeps the literal group parent and supplies an injective
numbering from the original oriented tree ranks. -/
noncomputable def centralEncoding (D : OrderedBranchPacketData) [Fintype D.E]
    (c : D.E) (hc : D.parent c=none) (n : D.E → ℕ) (hn : ∀ e,0<n e)
    (rank : D.E → ℕ) (hinj : Function.Injective rank) (hpos : ∀ e,0<rank e)
    (hrank : ∀ e f,D.parent e=some f → rank f<rank e) :
    RootedEdgeEncoding ((centralSkeleton D c hc).quotient n) ⟨c,⟨0,hn c⟩⟩ := by
  classical
  let R : D.E → ℕ := fun e => if e=c then 0 else rank e
  have hinjR : Function.Injective R := by
    intro e f h
    by_cases he : e=c <;> by_cases hf : f=c
    · exact he.trans hf.symm
    · have hp := hpos f
      simp only [R,he,hf,if_true,if_false] at h
      omega
    · have hp := hpos e
      simp only [R,he,hf,if_true,if_false] at h
      omega
    · exact hinj (by simpa only [R,he,hf,if_false] using h)
  apply (centralSkeleton D c hc).encoding n hn c ?_ R hinjR (by simp [R])
    (centralSkeleton_parent_rank D c hc rank hpos hrank)
  intro e
  by_cases he : e=c
  · simp [centralSkeleton,he]
  · cases hp : D.parent e <;> simp [centralSkeleton,he,hp]

@[simp] theorem centralEncoding_parent (D : OrderedBranchPacketData) [Fintype D.E]
    (c : D.E) (hc : D.parent c=none) (n : D.E → ℕ) (hn : ∀ e,0<n e)
    (rank : D.E → ℕ) (hinj : Function.Injective rank) (hpos : ∀ e,0<rank e)
    (hrank : ∀ e f,D.parent e=some f → rank f<rank e) :
    (centralEncoding D c hc n hn rank hinj hpos hrank).parent=
      (centralSkeleton D c hc).vertexParent n hn := rfl

end ExactPath.PacketContraction
