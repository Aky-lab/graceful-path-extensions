import ExactPath.DecoratedContractionMarks

namespace ExactPath.DecoratedContraction
universe u v
variable {I : Type u} [DecidableEq I] {root : I}
    (central : {i : I // i≠root}) (k : {i : I // i≠root} → ℕ)
    (hk : ∀ e,3≤k e) (V : I → Type v)

/-- The exact old seed at a marked piece, and the empty fiber at ordinary
pieces. The equality records its original name rather than forgetting IDs. -/
def SeedFiber (p : Piece k) := Σ i : {i : I // seedPiece central k hk i=p},V i.val

/-- Regrouping seed fibers is a literal equivalence on all original vertices. -/
def seedFiberEquiv : (Σp,SeedFiber central k hk V p) ≃ Σi,V i where
  toFun x := ⟨x.2.1.val,x.2.2⟩
  invFun x := ⟨seedPiece central k hk x.1,⟨⟨x.1,rfl⟩,x.2⟩⟩
  left_inv := by
    rintro ⟨p,⟨⟨i,hi⟩,v⟩⟩
    dsimp
    cases hi
    rfl
  right_inv := by rintro ⟨i,v⟩; rfl

 theorem freePiece_seed_empty (e : {i : I // i≠root}) :
    IsEmpty (SeedFiber central k hk V (freePiece central k hk e)) :=
  ⟨fun x => freePiece_not_seed central k hk e x.1.val x.1.property.symm⟩

/-- A marked packet carries exactly its original seed, with no added copy. -/
def markedSeedEquiv (i : I) : SeedFiber central k hk V (seedPiece central k hk i) ≃ V i where
  toFun x := (seedPiece_injective central k hk x.1.property) ▸ x.2
  invFun v := ⟨⟨i,rfl⟩,v⟩
  left_inv := by
    rintro ⟨⟨j,hj⟩,v⟩
    have hji := seedPiece_injective central k hk hj
    subst j
    rfl
  right_inv := by intro v; rfl

variable [Fintype I] [∀i,Fintype (V i)]

 theorem seedFiber_card :
    Nat.card (Σp,SeedFiber central k hk V p)=∑i,Nat.card (V i) := by
  rw [Nat.card_congr (seedFiberEquiv central k hk V),Nat.card_sigma]

/-- Connector interiors, the child seed and (only for the central group) the
root seed are the exact requested vertex budget for each major connector. -/
noncomputable def groupTotal (length : {i : I // i≠root} → ℕ) (e : {i : I // i≠root}) : ℕ :=
  length e+Nat.card (V e.val)+(if e=central then Nat.card (V root) else 0)

 theorem sum_groupTotal (length : {i : I // i≠root} → ℕ) :
    (∑e,groupTotal central V length e)=Nat.card (Vertex V length) := by
  have hi := Fintype.sum_subtype_add_sum_subtype (fun i : I => i≠root) (fun i => Nat.card (V i))
  have hr : (∑i : {i : I // ¬i≠root},Nat.card (V i.val))=Nat.card (V root) := by
    letI : Unique {i : I // ¬i≠root} := {
      default := ⟨root,by simp⟩
      uniq := by intro x; apply Subtype.ext; simpa using x.property }
    rw [Fintype.sum_unique]
    rfl
  rw [hr] at hi
  rw [vertex_card]
  simp only [groupTotal,Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ,if_true]
  omega

end ExactPath.DecoratedContraction
