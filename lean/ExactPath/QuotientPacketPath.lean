import ExactPath.QuotientPacketMargin

namespace ExactPath.QuotientPacket

/-- Reindex a complete alpha indexing by an actual graph isomorphism. -/
def pullbackIndexing {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {a b : ℕ} (F : AlphaIndexing H a b) (e : G ≃g H) : AlphaIndexing G a b where
  nonempty := F.nonempty
  vertex := e.toEquiv.trans F.vertex
  colors := e.mapEdgeSet.trans F.colors
  cross _ _ h := F.cross (e.map_rel_iff.mpr h)
  edge_sum t := by
    have ht := F.edge_sum (e.mapEdgeSet t)
    rcases t with ⟨t,ht'⟩
    induction t using Sym2.inductionOn with
    | _ x y => exact ht

def pathReversal (n : ℕ) : SimpleGraph.pathGraph n ≃g SimpleGraph.pathGraph n where
  toEquiv := Fin.revPerm
  map_rel_iff' := by
    intro x y
    simp only [SimpleGraph.pathGraph_adj,Fin.revPerm_apply,Fin.val_rev]
    have := x.isLt
    have := y.isLt
    omega

@[simp] theorem pathReversal_first (n : ℕ) (hn : 0<n) :
    pathReversal n (pathFirst hn) = pathLast hn := by
  apply Fin.ext
  simp [pathReversal,pathFirst,pathLast,Fin.val_rev]

@[simp] theorem pathReversal_last (n : ℕ) (hn : 0<n) :
    pathReversal n (pathLast hn) = pathFirst hn := by
  apply Fin.ext
  simp [pathReversal,pathFirst,pathLast,Fin.val_rev]
  omega

 theorem path_endpoint_margin_pos {n a b : ℕ} (hn : 0<n)
    (F : AlphaIndexing (SimpleGraph.pathGraph n) a b) :
    margin (bandWidth (F.vertex (pathFirst hn))) (physicalIndex (F.vertex (pathFirst hn))) =
      margin (bandWidth (F.vertex (pathLast hn))) (physicalIndex (F.vertex (pathLast hn))) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  exact path_endpoint_margin F

/-- Arbitrary prescribed physical coordinate at the first endpoint, with either
numerical band orientation. Nonmidpoint is a sufficient uniform hypothesis. -/
 theorem exists_path_first_physical (n t : ℕ) (hn : 0<n)
    (ht : t < (n+1)/2) (hmid : 2*t ≠ (n+1)/2-1) (low : Bool) :
    ∃ F : AlphaIndexing (SimpleGraph.pathGraph n)
      (if low then (n+1)/2 else n/2) (if low then n/2 else (n+1)/2),
      (F.vertex (pathFirst hn)).isLeft = low ∧
      physicalIndex (F.vertex (pathFirst hn)) = t := by
  cases low with
  | true =>
    have he : AllowedPathEndpoint n t := ⟨ht, by right; omega⟩
    obtain ⟨F,hfirst,_,hclass,_⟩ := exists_alpha_indexing_path n t he
    refine ⟨F,hclass,?_⟩
    cases hx : F.vertex (pathFirst hn) with
    | inl x => simpa [hx,classIndex,physicalIndex] using hfirst
    | inr x => simp [hx] at hclass
  | false =>
    let e := (n+1)/2-1-t
    have he : AllowedPathEndpoint n e := by
      constructor
      · dsimp [e]; omega
      · right; dsimp [e]; omega
    obtain ⟨F,hfirst,_,hclass,_⟩ := exists_alpha_indexing_path n e he
    refine ⟨F.swapClasses, ?_, ?_⟩
    · change (Sum.swap (F.vertex (pathFirst hn))).isLeft = false
      cases hx : F.vertex (pathFirst hn) <;> simp_all
    · cases hx : F.vertex (pathFirst hn) with
      | inl x =>
        have hidx : x.val=e := by simpa [hx,classIndex] using hfirst
        change physicalIndex (Sum.swap (F.vertex (pathFirst hn)))=t
        rw [hx]
        change (n+1)/2-1-x.val=t
        rw [hidx]
        dsimp [e] at hidx
        omega
      | inr x => simp [hx] at hclass

/-- A literal endpoint of the fixed path, not an abstract extension port. -/
def pathTip (n : ℕ) (hn : 0<n) (first : Bool) : Fin n :=
  if first then pathFirst hn else pathLast hn

/-- Either prescribed endpoint can be the entry; reversal retains all actual
path vertices and edges. The other endpoint automatically has equal margin. -/
 theorem exists_path_tip_physical (n t : ℕ) (hn : 0<n)
    (ht : t < (n+1)/2) (hmid : 2*t ≠ (n+1)/2-1) (low first : Bool) :
    ∃ F : AlphaIndexing (SimpleGraph.pathGraph n)
      (if low then (n+1)/2 else n/2) (if low then n/2 else (n+1)/2),
      (F.vertex (pathTip n hn first)).isLeft = low ∧
      physicalIndex (F.vertex (pathTip n hn first)) = t ∧
      ∀ other : Bool,
        margin (bandWidth (F.vertex (pathTip n hn other)))
          (physicalIndex (F.vertex (pathTip n hn other))) =
        margin (bandWidth (F.vertex (pathTip n hn first))) t := by
  obtain ⟨F,hclass,hindex⟩ := exists_path_first_physical n t hn ht hmid low
  cases first with
  | true =>
    refine ⟨F,hclass,hindex,?_⟩
    intro other
    cases other with
    | true => simp [pathTip,hindex]
    | false =>
      simpa [pathTip,hindex] using (path_endpoint_margin_pos hn F).symm
  | false =>
    let H := pullbackIndexing F (pathReversal n)
    have hv (x : Fin n) : H.vertex x = F.vertex (pathReversal n x) := rfl
    have hc : (H.vertex (pathLast hn)).isLeft=low := by rw [hv,pathReversal_last]; exact hclass
    have hi : physicalIndex (H.vertex (pathLast hn))=t := by rw [hv,pathReversal_last]; exact hindex
    refine ⟨H,hc,hi,?_⟩
    intro other
    cases other with
    | true => simpa [pathTip,hi] using path_endpoint_margin_pos hn H
    | false => simp [pathTip,hi]

end ExactPath.QuotientPacket
