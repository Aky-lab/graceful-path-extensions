import ExactPath.PacketContractionPieces
import ExactPath.QuotientPacketPortMap
import ExactPath.QuotientPacketPath

namespace ExactPath.PacketContraction.Skeleton

variable (S : Skeleton) (k : S.Group → ℕ) (w : ∀ e, Fin (k e) → ℕ)

/-- Exclude two-cycles in the size-free attachment relation. -/
def ParentAsymmetric : Prop :=
  ∀ e f b d, S.parent e = some (f,b) → S.parent f ≠ some (e,d)

theorem atEnd_unique {n : ℕ} {x y : Fin n} {b : Bool}
    (hx : atEnd x b) (hy : atEnd y b) : x = y := by
  apply Fin.ext
  cases b <;> simp only [atEnd, Bool.false_eq_true, ↓reduceIte] at hx hy <;> omega

/-- A quotient edge has exactly one ordered pair of expanded endpoints. -/
theorem cross_unique (ha : S.ParentAsymmetric) (hw : ∀ e i, 0 < w e i)
    {p q : Σ e, Fin (k e)} (hpq : p ≠ q)
    {x x' : Fin (w p.1 p.2)} {y y' : Fin (w q.1 q.2)}
    (h : (S.pieces k w hw).Adj ⟨p,x⟩ ⟨q,y⟩)
    (h' : (S.pieces k w hw).Adj ⟨p,x'⟩ ⟨q,y'⟩) :
    x = x' ∧ y = y' := by
  rcases p with ⟨e,i⟩
  rcases q with ⟨f,j⟩
  by_cases hef : e = f
  · subst f
    have hn (b) : S.parent e ≠ some (e,b) := fun hh => S.parent_ne _ _ _ hh rfl
    have hij : i.val ≠ j.val := by
      intro hh
      exact hpq (by congr; exact Fin.ext hh)
    simp only [pieces, hn, false_and, exists_false, or_false, true_and] at h h'
    rcases h with ⟨hi,_⟩ | ⟨hi,hx,hy⟩ | ⟨hi,hy,hx⟩ <;>
      rcases h' with ⟨hi',_⟩ | ⟨hi',hx',hy'⟩ | ⟨hi',hy',hx'⟩
    all_goals first | exact (hij hi).elim | exact (hij hi').elim |
      (constructor <;> apply Fin.ext <;> omega)
  · simp only [pieces, hef, false_and, false_or] at h h'
    rcases h with ⟨b,hp,_,hx,_,hy⟩ | ⟨b,hp,_,hy,_,hx⟩ <;>
      rcases h' with ⟨d,hp',_,hx',_,hy'⟩ | ⟨d,hp',_,hy',_,hx'⟩
    · have hb : b = d := by simpa using congrArg (fun o => o.map Prod.snd) (hp.symm.trans hp')
      subst d
      exact ⟨atEnd_unique hx hx', Fin.ext (hy.trans hy'.symm)⟩
    · exact (ha _ _ _ _ hp hp').elim
    · exact (ha _ _ _ _ hp hp').elim
    · have hb : b = d := by simpa using congrArg (fun o => o.map Prod.snd) (hp.symm.trans hp')
      subst d
      exact ⟨Fin.ext (hx.trans hx'.symm), atEnd_unique hy hy'⟩

/-- Ports are obtained from actual links, rather than supplied by a provider. -/
noncomputable def packetPorts (hw : ∀ e i, 0 < w e i) :
    QuotientPacket.Ports (S.quotient k) (fun p => Fin (w p.1 p.2)) where
  left e := ⟨e.val.out.1, (S.lift_adj k w hw (by
    change s(e.val.out.1,e.val.out.2) ∈ (S.quotient k).edgeSet
    exact (show s(e.val.out.1,e.val.out.2) = e.val from e.val.out_eq).symm ▸ e.property)).choose⟩
  right e := ⟨e.val.out.2, (S.lift_adj k w hw (by
    change s(e.val.out.1,e.val.out.2) ∈ (S.quotient k).edgeSet
    exact (show s(e.val.out.1,e.val.out.2) = e.val from e.val.out_eq).symm ▸ e.property)).choose_spec.choose⟩
  endpoints e := e.val.out_eq

theorem packetPorts_adj (hw : ∀ e i, 0 < w e i) (e : (S.quotient k).edgeSet) :
    (S.pieces k w hw).Adj ((S.packetPorts k w hw).left e)
      ((S.packetPorts k w hw).right e) :=
  (S.lift_adj k w hw (by
    change s(e.val.out.1,e.val.out.2) ∈ (S.quotient k).edgeSet
    exact (show s(e.val.out.1,e.val.out.2) = e.val from e.val.out_eq).symm ▸ e.property)).choose_spec.choose_spec

theorem packetPorts_edge (ha : S.ParentAsymmetric) (hw : ∀ e i, 0 < w e i)
    {p q : Σ e, Fin (k e)} (hpq : p ≠ q)
    {x : Fin (w p.1 p.2)} {y : Fin (w q.1 q.2)}
    (h : (S.pieces k w hw).Adj ⟨p,x⟩ ⟨q,y⟩) :
    let e : (S.quotient k).edgeSet := ⟨s(p,q), S.project_adj k w hw hpq h⟩
    s((S.packetPorts k w hw).left e, (S.packetPorts k w hw).right e) = s(⟨p,x⟩,⟨q,y⟩) := by
  dsimp only
  let e : (S.quotient k).edgeSet := ⟨s(p,q), S.project_adj k w hw hpq h⟩
  have he := (S.packetPorts k w hw).endpoints e
  have hb := S.packetPorts_adj k w hw e
  rcases hl : (S.packetPorts k w hw).left e with ⟨a,u⟩
  rcases hr : (S.packetPorts k w hw).right e with ⟨b,v⟩
  rw [hl,hr] at he
  change s(a,b) = s(p,q) at he
  rw [hl,hr] at hb
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨rfl,rfl⟩ := S.cross_unique k w ha hw hpq hb h
    rfl
  · obtain ⟨rfl,rfl⟩ := S.cross_unique k w ha hw hpq hb.symm h
    exact Sym2.eq_swap

/-- Literal equality with the actual quotient-packet construction. -/
theorem pieces_eq_packetGraph (ha : S.ParentAsymmetric) (hw : ∀ e i, 0 < w e i) :
    S.pieces k w hw = QuotientPacket.graph (S.quotient k)
      (fun p => Fin (w p.1 p.2)) (fun _ => SimpleGraph.pathGraph _) (S.packetPorts k w hw) := by
  apply SimpleGraph.ext
  funext u v
  apply propext
  rcases u with ⟨p,x⟩
  rcases v with ⟨q,y⟩
  constructor
  · intro h
    by_cases hpq : p = q
    · subst q
      exact (QuotientPacket.inclusion _ _ _ _ p).map_rel ((S.pieces_same k w hw p x y).mp h)
    · have he := S.packetPorts_edge k w ha hw hpq h
      have hb := QuotientPacket.bridge (S.quotient k) (fun p => Fin (w p.1 p.2))
        (fun _ => SimpleGraph.pathGraph _) (S.packetPorts k w hw)
        ⟨s(p,q), S.project_adj k w hw hpq h⟩
      change s(_,_) ∈ (QuotientPacket.graph _ _ _ _).edgeSet at hb
      rw [he] at hb
      exact hb
  · intro h
    change s(⟨p,x⟩,⟨q,y⟩) ∈ (QuotientPacket.graph (S.quotient k) (fun p => Fin (w p.1 p.2)) (fun _ => SimpleGraph.pathGraph _) (S.packetPorts k w hw)).edgeSet at h
    rw [QuotientPacket.graph_edgeSet] at h
    obtain ⟨a,ha'⟩ := h
    cases a with
    | inl a =>
      rcases a with ⟨i,t,ht⟩
      induction t using Sym2.inductionOn with
      | _ u v =>
        have hi := (S.pieces_same k w hw i u v).mpr ht
        change s(⟨i,u⟩,⟨i,v⟩) ∈ (S.pieces k w hw).edgeSet at hi
        change s((⟨i,u⟩ : PieceVertex S k w),⟨i,v⟩) = s(⟨p,x⟩,⟨q,y⟩) at ha'
        rw [ha'] at hi
        exact hi
    | inr e =>
      have hb := S.packetPorts_adj k w hw e
      change s(_,_) ∈ (S.pieces k w hw).edgeSet at hb
      change s(_,_) = s((⟨p,x⟩ : PieceVertex S k w),⟨q,y⟩) at ha'
      rw [ha'] at hb
      exact hb

/-- The Boolean is `true` for the first endpoint, as required by `pathTip`.
Using two vertices makes this choice independent of all replacement sizes. -/
noncomputable def boolPorts : QuotientPacket.Ports (S.quotient k) (fun _ => Bool) :=
  (S.packetPorts k (fun _ _ => 2) (by intro _ _; exact Nat.zero_lt_succ 1)).map
    (fun _ x => decide (x.val = 0))

def resizeTip {n : ℕ} (hn : 0 < n) (x : Fin 2) : Fin n :=
  QuotientPacket.pathTip n hn (decide (x.val = 0))

theorem resizeTip_zero {n : ℕ} (hn : 0 < n) {x : Fin 2} (hx : x.val = 0) :
    (resizeTip hn x).val = 0 := by simp [resizeTip, QuotientPacket.pathTip, hx, pathFirst]

theorem resizeTip_last {n : ℕ} (hn : 0 < n) {x : Fin 2} (hx : x.val + 1 = 2) :
    (resizeTip hn x).val + 1 = n := by
  have hx' : x.val ≠ 0 := by omega
  simp [resizeTip, QuotientPacket.pathTip, hx', pathLast]
  omega

theorem resizeTip_atEnd {n : ℕ} (hn : 0 < n) {x : Fin 2} {b : Bool}
    (hx : atEnd x b) : atEnd (resizeTip hn x) b := by
  cases b
  · exact resizeTip_zero hn hx
  · exact resizeTip_last hn hx

theorem resize_adj (hw : ∀ e i, 0 < w e i)
    {p q : Σ e, Fin (k e)} (hpq : p ≠ q) {x y : Fin 2}
    (h : (S.pieces k (fun _ _ => 2) (by intro _ _; exact Nat.zero_lt_succ 1)).Adj ⟨p,x⟩ ⟨q,y⟩) :
    (S.pieces k w hw).Adj ⟨p,resizeTip (hw p.1 p.2) x⟩ ⟨q,resizeTip (hw q.1 q.2) y⟩ := by
  rcases p with ⟨e,i⟩
  rcases q with ⟨f,j⟩
  rcases h with ⟨hef,h⟩ | ⟨b,hp,hi,hx,hj,hy⟩ | ⟨b,hp,hj,hy,hi,hx⟩
  · left
    refine ⟨hef, ?_⟩
    rcases h with ⟨hij,_⟩ | ⟨hij,hx,hy⟩ | ⟨hij,hy,hx⟩
    · change e=f at hef
      subst f
      exact (hpq (by congr; exact Fin.ext hij)).elim
    · exact Or.inr (Or.inl ⟨hij,resizeTip_last _ hx,resizeTip_zero _ hy⟩)
    · exact Or.inr (Or.inr ⟨hij,resizeTip_last _ hy,resizeTip_zero _ hx⟩)
  · exact Or.inr (Or.inl ⟨b,hp,hi,resizeTip_atEnd _ hx,hj,resizeTip_zero _ hy⟩)
  · exact Or.inr (Or.inr ⟨b,hp,hj,resizeTip_atEnd _ hy,hi,resizeTip_zero _ hx⟩)

/-- Every resized Boolean bridge is the unique actual piece bridge. -/
theorem boolPorts_map_eq (ha : S.ParentAsymmetric) (hw : ∀ e i, 0 < w e i) :
    (S.boolPorts k).map (fun p => QuotientPacket.pathTip (w p.1 p.2) (hw p.1 p.2)) =
      S.packetPorts k w hw := by
  apply QuotientPacket.ports_ext
  all_goals
    funext e
    have h := S.packetPorts_adj k (fun _ _ => 2) (by intro _ _; exact Nat.zero_lt_succ 1) e
    have hne := QuotientPacket.left_ne_right (S.quotient k) (fun _ => Fin 2)
      (S.packetPorts k (fun _ _ => 2) (by intro _ _; exact Nat.zero_lt_succ 1)) e
    have hm := S.resize_adj k w hw hne h
    have ht := S.packetPorts_adj k w hw e
    have hu := S.cross_unique k w ha hw hne hm ht
    first | exact congrArg (Sigma.mk _) hu.1 | exact congrArg (Sigma.mk _) hu.2

/-- The fixed Boolean endpoint data realizes every positive replacement. -/
theorem pieces_eq_boolPacketGraph (ha : S.ParentAsymmetric) (hw : ∀ e i, 0 < w e i) :
    S.pieces k w hw = QuotientPacket.graph (S.quotient k)
      (fun p => Fin (w p.1 p.2)) (fun _ => SimpleGraph.pathGraph _)
      ((S.boolPorts k).map (fun p => QuotientPacket.pathTip (w p.1 p.2) (hw p.1 p.2))) := by
  rw [S.boolPorts_map_eq k w ha hw]
  exact S.pieces_eq_packetGraph k w ha hw

end ExactPath.PacketContraction.Skeleton
