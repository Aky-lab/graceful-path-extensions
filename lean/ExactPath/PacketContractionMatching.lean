import ExactPath.PacketContractionTopology
import ExactPath.ValleyQuotientBalance

namespace ExactPath.PacketContraction.Skeleton

/-- Pair consecutive vertices inside each even-sized group. None of the
inter-group edges is used, so this is independent of the skeleton's shape. -/
def perfectPairing (S : Skeleton) (k : S.Group → ℕ) (heven : ∀ e,k e%2=0) :
    ValleyPerfectPairing (S.quotient k) where
  mate x := ⟨x.1,(valleyEvenPathPairing_of_even (k x.1) (heven x.1)).mate x.2⟩
  involutive := by
    rintro ⟨e,i⟩
    change (⟨e, (valleyEvenPathPairing_of_even (k e) (heven e)).mate
      ((valleyEvenPathPairing_of_even (k e) (heven e)).mate i)⟩ : Σe,Fin (k e))=⟨e,i⟩
    rw [(valleyEvenPathPairing_of_even (k e) (heven e)).involutive]
  adjacent := by
    rintro ⟨e,i⟩
    apply Or.inl
    refine ⟨rfl,?_⟩
    simpa only [SimpleGraph.pathGraph_adj] using (valleyEvenPathPairing_of_even (k e) (heven e)).adjacent i

/-- Every alpha order on an even-group quotient has equal classes, not merely
the particular order used in a construction. -/
theorem alpha_balance (S : Skeleton) (k : S.Group → ℕ) (heven : ∀ e,k e%2=0)
    {a b : ℕ} (F : AlphaIndexing (S.quotient k) a b) : a=b :=
  (S.perfectPairing k heven).alpha_balance F

/-- The exact midpoint cut required by the general alpha compound lift follows
from the actual consecutive-group perfect matching. -/
theorem alpha_midpoint (S : Skeleton) (k : S.Group → ℕ) (heven : ∀ e,k e%2=0)
    {n : ℕ} (F : AlphaLabeling (S.quotient k) n) :
    2*F.cut=n+1 ∧ F.cut=(n+1)/2 :=
  (S.perfectPairing k heven).alpha_midpoint F

theorem exists_alpha_midpoint (S : Skeleton) (k : S.Group → ℕ)
    (heven : ∀ e,k e%2=0) (h : Alpha (S.quotient k)) :
    ∃ n, ∃ F : AlphaLabeling (S.quotient k) n, 2*F.cut=n+1 := by
  obtain ⟨n,⟨F⟩⟩ := h
  exact ⟨n,F,(S.alpha_midpoint k heven F).1⟩

end ExactPath.PacketContraction.Skeleton
