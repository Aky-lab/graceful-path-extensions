import ExactPath.PacketContractionEncoding
import ExactPath.DecoratedContractionPreservation

namespace ExactPath.DecoratedSparse
open PacketContraction
open PacketContraction.Skeleton

 theorem exists_parent_spine_port (S : Skeleton) (k : S.Group → ℕ) (hk : ∀e,0<k e)
    (c : S.Group) (hc : ∀e,S.parent e=none ↔ e=c)
    (w : ∀e,Fin (k e) → ℕ) (hw : ∀e i,0<w e i)
    (q : Σe,Fin (k e)) (hq : q≠⟨c,⟨0,hk c⟩⟩) :
    ∃ x : Fin (w (S.vertexParent k hk q).1 (S.vertexParent k hk q).2),
      (S.pieces k w hw).Adj ⟨S.vertexParent k hk q,x⟩ ⟨q,⟨0,hw q.1 q.2⟩⟩ ∧
      ((q.1=(S.vertexParent k hk q).1 ∧ (S.vertexParent k hk q).2.val+1=q.2.val ∧
        x.val+1=w (S.vertexParent k hk q).1 (S.vertexParent k hk q).2) ∨
       ∃ b,S.parent q.1=some ((S.vertexParent k hk q).1,b) ∧
         atEnd (S.vertexParent k hk q).2 b ∧ atEnd x b ∧ q.2.val=0) := by
  classical
  let p := S.vertexParent k hk q
  have hr := (S.vertexParent_eq_iff k hk c hc q p).mp ⟨hq,rfl⟩
  rcases hr with ⟨he,hi⟩ | ⟨b,hb,hp,hq0⟩
  · let x : Fin (w p.1 p.2) := ⟨w p.1 p.2-1,by have := hw p.1 p.2; omega⟩
    have hx : x.val+1=w p.1 p.2 := by dsimp [x]; have := hw p.1 p.2; omega
    refine ⟨x,?_,Or.inl ⟨he,hi,hx⟩⟩
    exact Or.inl ⟨he.symm,Or.inr (Or.inl ⟨hi.symm,hx,rfl⟩)⟩
  · let x : Fin (w p.1 p.2) := if b then
      ⟨w p.1 p.2-1,by have := hw p.1 p.2; omega⟩ else ⟨0,hw p.1 p.2⟩
    have hx : atEnd x b := by
      cases b <;> simp only [x,atEnd,Bool.false_eq_true,ite_false,ite_true]
      have := hw p.1 p.2
      omega
    refine ⟨x,?_,Or.inr ⟨b,hb,hp,hx,hq0⟩⟩
    exact Or.inr (Or.inl ⟨b,hb,hp,hx,hq0,rfl⟩)

noncomputable def parentSpinePort (S : Skeleton) (k : S.Group → ℕ) (hk : ∀e,0<k e)
    (c : S.Group) (hc : ∀e,S.parent e=none ↔ e=c)
    (w : ∀e,Fin (k e) → ℕ) (hw : ∀e i,0<w e i)
    (q : Σe,Fin (k e)) (hq : q≠⟨c,⟨0,hk c⟩⟩) :
    Fin (w (S.vertexParent k hk q).1 (S.vertexParent k hk q).2) :=
  (exists_parent_spine_port S k hk c hc w hw q hq).choose

 theorem parentSpinePort_adj (S : Skeleton) (k : S.Group → ℕ) (hk : ∀e,0<k e)
    (c : S.Group) (hc : ∀e,S.parent e=none ↔ e=c)
    (w : ∀e,Fin (k e) → ℕ) (hw : ∀e i,0<w e i)
    (q : Σe,Fin (k e)) (hq : q≠⟨c,⟨0,hk c⟩⟩) :
    (S.pieces k w hw).Adj ⟨S.vertexParent k hk q,parentSpinePort S k hk c hc w hw q hq⟩
      ⟨q,⟨0,hw q.1 q.2⟩⟩ :=
  (exists_parent_spine_port S k hk c hc w hw q hq).choose_spec.1

 theorem parentSpinePort_linear (S : Skeleton) (k : S.Group → ℕ) (hk : ∀e,0<k e)
    (c : S.Group) (hc : ∀e,S.parent e=none ↔ e=c)
    (w : ∀e,Fin (k e) → ℕ) (hw : ∀e i,0<w e i)
    (q : Σe,Fin (k e)) (hq : q≠⟨c,⟨0,hk c⟩⟩) (hi : q.2.val≠0) :
    (parentSpinePort S k hk c hc w hw q hq).val+1=
      w (S.vertexParent k hk q).1 (S.vertexParent k hk q).2 := by
  rcases (exists_parent_spine_port S k hk c hc w hw q hq).choose_spec.2 with h | ⟨b,hb,hp,hx,hz⟩
  · exact h.2.2
  · exact (hi hz).elim

 theorem parentSpinePort_first (S : Skeleton) (k : S.Group → ℕ) (hk : ∀e,0<k e)
    (c : S.Group) (hc : ∀e,S.parent e=none ↔ e=c)
    (w : ∀e,Fin (k e) → ℕ) (hw : ∀e i,0<w e i)
    (q : Σe,Fin (k e)) (hq : q≠⟨c,⟨0,hk c⟩⟩) (hi : q.2.val=0) :
    ∃ b,S.parent q.1=some ((S.vertexParent k hk q).1,b) ∧
      atEnd (S.vertexParent k hk q).2 b ∧
      atEnd (parentSpinePort S k hk c hc w hw q hq) b := by
  rcases (exists_parent_spine_port S k hk c hc w hw q hq).choose_spec.2 with h | ⟨b,hb,hp,hx,hz⟩
  · omega
  · exact ⟨b,hb,hp,hx⟩

end ExactPath.DecoratedSparse
