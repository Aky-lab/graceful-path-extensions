import ExactPath.PacketContractionTopology
import ExactPath.PacketContractionCoordinates

namespace ExactPath.PacketContraction.Skeleton

variable (S : Skeleton) (k : S.Group → ℕ) (w : ∀ e, Fin (k e) → ℕ)

abbrev PieceVertex := Σ p : (Σ e, Fin (k e)), Fin (w p.1 p.2)

/-- Flattening preserves the group name and uses consecutive interval offsets.
It is constructed for arbitrary sizes, with no target isomorphism input. -/
def flatten : PieceVertex S k w ≃ (Σ e, Fin (∑ i, w e i)) :=
  (Equiv.sigmaAssoc (fun e i => Fin (w e i))).trans (Equiv.sigmaCongrRight fun _ => finSigmaFinEquiv)

/-- Literal expanded adjacency: paths within pieces, consecutive-piece links,
and the fixed original group attachment links. -/
def pieces (hw : ∀ e i, 0 < w e i) : SimpleGraph (PieceVertex S k w) where
  Adj x y :=
    (x.1.1=y.1.1 ∧
      (((x.1.2.val=y.1.2.val) ∧ (x.2.val+1=y.2.val ∨ y.2.val+1=x.2.val)) ∨
       (y.1.2.val=x.1.2.val+1 ∧ x.2.val+1=w x.1.1 x.1.2 ∧ y.2.val=0) ∨
       (x.1.2.val=y.1.2.val+1 ∧ y.2.val+1=w y.1.1 y.1.2 ∧ x.2.val=0))) ∨
    (∃ b, S.parent y.1.1=some (x.1.1,b) ∧
      atEnd x.1.2 b ∧ atEnd x.2 b ∧ y.1.2.val=0 ∧ y.2.val=0) ∨
    (∃ b, S.parent x.1.1=some (y.1.1,b) ∧
      atEnd y.1.2 b ∧ atEnd y.2 b ∧ x.1.2.val=0 ∧ x.2.val=0)
  symm := by
    intro x y h
    rcases h with ⟨he,h⟩ | h | h
    · left
      refine ⟨he.symm, ?_⟩
      rcases h with ⟨hi,h⟩ | h | h
      · exact Or.inl ⟨hi.symm,h.symm⟩
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  loopless := ⟨by
    intro x h
    rcases h with ⟨_,h⟩ | ⟨b,h,_⟩ | ⟨b,h,_⟩
    · rcases h with ⟨_,h⟩ | h | h <;> omega
    · exact S.parent_ne _ _ _ h rfl
    · exact S.parent_ne _ _ _ h rfl⟩

theorem flatten_atEnd (hw : ∀ e i, 0 < w e i) (e : S.Group)
    (i : Fin (k e)) (x : Fin (w e i)) (b : Bool) :
    atEnd (finSigmaFinEquiv ⟨i,x⟩) b ↔ atEnd i b ∧ atEnd x b := by
  cases b
  · exact coordinate_zero_iff _ (hw e) i x
  · exact coordinate_last_iff _ (hw e) i x

/-- Every edge, including attachment edges and boundary edges, is preserved
under the constructed flattening of arbitrary positive consecutive pieces. -/
def flattenIso (hw : ∀ e i, 0 < w e i) :
    S.pieces k w hw ≃g S.graph (fun e => ∑ i, w e i) where
  toEquiv := S.flatten k w
  map_rel_iff' := by
    rintro ⟨⟨e,i⟩,x⟩ ⟨⟨f,j⟩,y⟩
    dsimp only [flatten, Equiv.trans_apply, Equiv.sigmaAssoc, Equiv.sigmaCongrRight,
      Equiv.coe_fn_mk, graph, pieces]
    change ((e=f ∧ _) ∨ (∃ b, S.parent f=some (e,b) ∧ _ ∧ _) ∨
      (∃ b, S.parent e=some (f,b) ∧ _ ∧ _)) ↔ _
    simp only [flatten_atEnd S k w hw, coordinate_zero_iff _ (hw f),
      coordinate_zero_iff _ (hw e)]
    change ((e=f ∧ _) ∨ _) ↔ ((e=f ∧ _) ∨ _)
    apply or_congr _ (by simp only [and_assoc])
    by_cases he : e=f
    · subst f
      simp only [true_and, coordinate_succ_iff _ (hw e), Fin.ext_iff]
      tauto
    · simp [he]


@[simp] theorem pieces_same (hw : ∀ e i, 0 < w e i)
    (p : Σ e, Fin (k e)) (x y : Fin (w p.1 p.2)) :
    (S.pieces k w hw).Adj ⟨p,x⟩ ⟨p,y⟩ ↔ (SimpleGraph.pathGraph _).Adj x y := by
  have hn (b) : S.parent p.1 ≠ some (p.1,b) := fun h => S.parent_ne _ _ _ h rfl
  simp [pieces, hn, SimpleGraph.pathGraph_adj]

/-- Every link between distinct pieces projects to an actual quotient edge. -/
theorem project_adj (hw : ∀ e i, 0 < w e i)
    {p q : Σ e, Fin (k e)} {x : Fin (w p.1 p.2)} {y : Fin (w q.1 q.2)}
    (hpq : p ≠ q) (h : (S.pieces k w hw).Adj ⟨p,x⟩ ⟨q,y⟩) :
    (S.quotient k).Adj p q := by
  rcases p with ⟨e,i⟩
  rcases q with ⟨f,j⟩
  rcases h with ⟨hef,h⟩ | ⟨b,h,hi,hx,hj,hy⟩ | ⟨b,h,hj,hy,hi,hx⟩
  · left
    refine ⟨hef, ?_⟩
    rcases h with ⟨hij,_⟩ | ⟨hij,_⟩ | ⟨hij,_⟩
    · change e=f at hef
      subst f
      exact (hpq (by congr; exact Fin.ext hij)).elim
    · exact Or.inl hij.symm
    · exact Or.inr hij.symm
  · exact Or.inr (Or.inl ⟨b,h,hi,hj⟩)
  · exact Or.inr (Or.inr ⟨b,h,hj,hi⟩)

/-- Each size-independent quotient edge is realized by an endpoint link for
all positive choices of piece sizes. -/
theorem lift_adj (hw : ∀ e i, 0 < w e i)
    {p q : Σ e, Fin (k e)} (h : (S.quotient k).Adj p q) :
    ∃ (x : Fin (w p.1 p.2)) (y : Fin (w q.1 q.2)),
      (S.pieces k w hw).Adj ⟨p,x⟩ ⟨q,y⟩ := by
  rcases p with ⟨e,i⟩
  rcases q with ⟨f,j⟩
  rcases h with ⟨hef,hij⟩ | ⟨b,h,hi,hj⟩ | ⟨b,h,hj,hi⟩
  · rcases hij with hij | hij
    · refine ⟨pathLast (hw e i), pathFirst (hw f j), Or.inl ⟨hef, Or.inr (Or.inl ?_)⟩⟩
      simp only [pathLast, pathFirst, Fin.val_mk]
      have := hw e i
      exact ⟨hij.symm, by omega, trivial⟩
    · refine ⟨pathFirst (hw e i), pathLast (hw f j), Or.inl ⟨hef, Or.inr (Or.inr ?_)⟩⟩
      simp only [pathLast, pathFirst, Fin.val_mk]
      have := hw f j
      exact ⟨hij.symm, by omega, trivial⟩
  · cases b
    · exact ⟨pathFirst (hw e i),pathFirst (hw f j),
        Or.inr (Or.inl ⟨false,h,hi,rfl,hj,rfl⟩)⟩
    · refine ⟨pathLast (hw e i),pathFirst (hw f j), Or.inr (Or.inl ⟨true,h,hi,?_,hj,rfl⟩)⟩
      simp [atEnd,pathLast]; have := hw e i; omega
  · cases b
    · exact ⟨pathFirst (hw e i),pathFirst (hw f j),
        Or.inr (Or.inr ⟨false,h,hj,rfl,hi,rfl⟩)⟩
    · refine ⟨pathFirst (hw e i),pathLast (hw f j), Or.inr (Or.inr ⟨true,h,hj,?_,hi,rfl⟩)⟩
      simp [atEnd,pathLast]; have := hw f j; omega

/-- Exact connected-path contraction: the fibers are literal path graphs,
and distinct quotient vertices are adjacent exactly when their fibers have a link. -/
theorem quotient_adj_iff (hw : ∀ e i, 0 < w e i)
    {p q : Σ e, Fin (k e)} (hpq : p ≠ q) :
    (S.quotient k).Adj p q ↔ ∃ (x : Fin (w p.1 p.2)) (y : Fin (w q.1 q.2)),
      (S.pieces k w hw).Adj ⟨p,x⟩ ⟨q,y⟩ :=
  ⟨S.lift_adj k w hw, fun ⟨_,_,h⟩ => S.project_adj k w hw hpq h⟩

end ExactPath.PacketContraction.Skeleton
