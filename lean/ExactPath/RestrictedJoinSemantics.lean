import ExactPath.BlockJoinInterval
import ExactPath.RestrictedJoinAlphaObstruction

/-! The restricted recursion acts on actual graph labelings. Every alpha tree is
an allowed base, with no size bound. A join uses the literal interval order and
one bridge edge, and every outer edge crosses the insertion gap. -/
namespace ExactPath
universe u

inductive RestrictedJoin : {V : Type u} → {n : ℕ} →
    (G : SimpleGraph V) → GracefulLabeling G n → Prop
  | alpha {V : Type u} {n : ℕ} {G : SimpleGraph V}
      (f : AlphaLabeling G n) (tree : G.IsTree) :
      RestrictedJoin G f.toGracefulLabeling
  | join {V W : Type u} {n m : ℕ} {G : SimpleGraph V} {H : SimpleGraph W}
      (f : GracefulLabeling G n) (g : AlphaLabeling H m)
      (r : V) (w : W) (tree : H.IsTree)
      (F : GracefulLabeling (bridgeGraph G H r w) (n+m+1))
      (order : F.label = intervalLabel f g.toGracefulLabeling g.cut g.cut_le)
      (inner : RestrictedJoin G f) : RestrictedJoin (bridgeGraph G H r w) F
  | transport {V W : Type u} {n : ℕ} {G : SimpleGraph V} {H : SimpleGraph W}
      (e : G ≃g H) (f : GracefulLabeling H n)
      (built : RestrictedJoin H f) : RestrictedJoin G (f.pullback e)
  | reflect {V : Type u} {n : ℕ} {G : SimpleGraph V}
      (f : GracefulLabeling G n) (built : RestrictedJoin G f) :
      RestrictedJoin G f.complement

/-- Existence of a recursive all-crossing construction of the actual graph. -/
def RestrictedConstructible {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ n, ∃ f : GracefulLabeling G n, RestrictedJoin G f

namespace AlphaLabeling.Arms
variable {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}

def mapIso {c : V} {j : ℕ} (A : AlphaLabeling.Arms G c j) (e : G ≃g H) :
    AlphaLabeling.Arms H (e c) j where
  middle i := e (A.middle i)
  tip i := e (A.tip i)
  spoke i := e.map_rel_iff.mpr (A.spoke i)
  outer i := e.map_rel_iff.mpr (A.outer i)
  tips_injective := e.injective.comp A.tips_injective
  tip_ne_center i h := A.tip_ne_center i (e.injective h)

theorem middle_injective {c : V} {j : ℕ} (A : AlphaLabeling.Arms G c j)
    (hm : MatchingAwayFrom G c) : Function.Injective A.middle := by
  intro i j h
  apply A.tips_injective
  apply hm (A.spoke i).ne.symm (A.outer i)
    (h ▸ A.outer j) (A.tip_ne_center i) (A.tip_ne_center j)

end AlphaLabeling.Arms

theorem MatchingAwayFrom.mapIso {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    {c : V} (h : MatchingAwayFrom G c) (e : G ≃g H) : MatchingAwayFrom H (e c) := by
  intro a b d ha hab had hb hd
  apply e.symm.injective
  apply h (fun hh => ha (by simpa using congrArg e hh))
    (e.symm.map_rel_iff.mpr hab) (e.symm.map_rel_iff.mpr had)
    (fun hh => hb (by simpa using congrArg e hh))
    (fun hh => hd (by simpa using congrArg e hh))

end ExactPath
