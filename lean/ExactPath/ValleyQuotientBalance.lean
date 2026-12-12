import ExactPath.ValleyQuotientRobustExteriors

namespace ExactPath

/-- A constructive perfect matching, represented as its mate involution. -/
structure ValleyPerfectPairing {V : Type} (G : SimpleGraph V) where
  mate : V → V
  involutive : Function.Involutive mate
  adjacent : ∀ v, G.Adj v (mate v)

/-- A matching leaving exactly the specified attachment vertex unmatched. -/
structure ValleyNearPairing {V : Type} (G : SimpleGraph V) (r : V) where
  mate : V → V
  involutive : Function.Involutive mate
  fixed : mate r = r
  adjacent : ∀ v, v ≠ r → G.Adj v (mate v)

/-- An even path has its explicit consecutive-vertex perfect matching. -/
def valleyEvenPathPairing (n : ℕ) : ValleyPerfectPairing (SimpleGraph.pathGraph (2*n)) where
  mate i := ⟨if i.val%2=0 then i.val+1 else i.val-1, by
    have := i.isLt
    split_ifs <;> omega⟩
  involutive := by
    intro i
    apply Fin.ext
    dsimp
    split_ifs <;> omega
  adjacent := by
    intro i
    simp only [SimpleGraph.pathGraph_adj]
    split_ifs <;> omega

/-- An odd path has a consecutive-vertex matching missing its first vertex. -/
def valleyOddPathNearPairing (n : ℕ) :
    ValleyNearPairing (SimpleGraph.pathGraph (2*n+1)) (pathFirst (by omega)) where
  mate i := ⟨if i.val=0 then 0 else if i.val%2=1 then i.val+1 else i.val-1, by
    have := i.isLt
    split_ifs <;> omega⟩
  involutive := by
    intro i
    apply Fin.ext
    dsimp
    by_cases hz : i.val=0
    · simp [hz]
    · by_cases ho : i.val%2=1
      · have h1 : (i.val+1)%2 ≠ 1 := by omega
        simp [hz,ho,h1]
      · have h1 : (i.val-1)%2 = 1 := by omega
        have h2 : i.val-1 ≠ 0 := by omega
        simp [hz,ho,h1,h2]
        omega
  fixed := by apply Fin.ext; rfl
  adjacent := by
    intro i hi
    have hn : i.val ≠ 0 := by
      intro hh
      apply hi
      apply Fin.ext
      exact hh
    simp only [SimpleGraph.pathGraph_adj]
    split_ifs <;> omega

/-- Adding an odd piece to a perfectly matched component leaves only the
new piece's first vertex unmatched. The connecting bridge is not in the matching. -/
def ValleyPerfectPairing.addNear {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {w : W} (P : ValleyPerfectPairing G) (Q : ValleyNearPairing H w) (r : V) :
    ValleyNearPairing (bridgeGraph G H r w) (.inr w) where
  mate := Sum.map P.mate Q.mate
  involutive := by
    intro x
    cases x with
    | inl x => exact congrArg Sum.inl (P.involutive x)
    | inr x => exact congrArg Sum.inr (Q.involutive x)
  fixed := by simp [Q.fixed]
  adjacent := by
    intro x hx
    cases x with
    | inl x => simpa using P.adjacent x
    | inr x =>
      have hn : x ≠ w := by intro he; apply hx; simp [he]
      simpa using Q.adjacent x hn

/-- Join the two previously unmatched roots by the bridge itself. -/
noncomputable def ValleyNearPairing.bridge {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {r : V} {w : W} (P : ValleyNearPairing G r) (Q : ValleyNearPairing H w) :
    ValleyPerfectPairing (bridgeGraph G H r w) := by
  classical
  let f : V ⊕ W → V ⊕ W := fun x => match x with
    | .inl v => if v=r then .inr w else .inl (P.mate v)
    | .inr v => if v=w then .inl r else .inr (Q.mate v)
  refine ⟨f,?_,?_⟩
  · intro x
    cases x with
    | inl x =>
      by_cases hx : x=r
      · simp [f,hx]
      · have hn : P.mate x ≠ r := by
          intro he
          have hh := congrArg P.mate he
          rw [P.involutive,P.fixed] at hh
          exact hx hh
        simpa [f,hx,hn] using P.involutive x
    | inr x =>
      by_cases hx : x=w
      · simp [f,hx]
      · have hn : Q.mate x ≠ w := by
          intro he
          have hh := congrArg Q.mate he
          rw [Q.involutive,Q.fixed] at hh
          exact hx hh
        simpa [f,hx,hn] using Q.involutive x
  · intro x
    cases x with
    | inl x =>
      by_cases hx : x=r
      · simp [f,hx,bridgeGraph,SimpleGraph.edge_adj]
      · simpa [f,hx] using P.adjacent x hx
    | inr x =>
      by_cases hx : x=w
      · simp [f,hx,bridgeGraph,SimpleGraph.edge_adj]
      · simpa [f,hx] using Q.adjacent x hx

/-- A perfect matching forces equal class sizes in every alpha indexing. -/
theorem ValleyPerfectPairing.alpha_balance {V : Type} {G : SimpleGraph V}
    (P : ValleyPerfectPairing G) {a b : ℕ} (F : AlphaIndexing G a b) : a=b := by
  classical
  let E : (Fin a ⊕ Fin b) ≃ (Fin a ⊕ Fin b) :=
    F.vertex.symm.trans ((show V ≃ V from ⟨P.mate,P.mate,P.involutive,P.involutive⟩).trans F.vertex)
  have hc (x : Fin a ⊕ Fin b) : (E x).isLeft ≠ x.isLeft := by
    have hh := F.cross (P.adjacent (F.vertex.symm x))
    simpa [E] using hh.symm
  have he := E.sum_comp (fun x => if x.isLeft then (1:ℕ) else 0)
  have hflip (x : Fin a ⊕ Fin b) :
      (if (E x).isLeft then (1:ℕ) else 0) = if x.isLeft then 0 else 1 := by
    have hh := hc x
    cases hx : x.isLeft <;> cases hy : (E x).isLeft <;> simp_all
  simp_rw [hflip] at he
  simp only [Fintype.sum_sum_type] at he
  simpa using he.symm

def valleyEvenPathPairing_of_even (n : ℕ) (he : n%2=0) :
    ValleyPerfectPairing (SimpleGraph.pathGraph n) := by
  have hn : n=2*(n/2) := by omega
  rw [hn]
  exact valleyEvenPathPairing (n/2)

def valleyOddPathNearPairing_of_odd (n : ℕ) (hp : 0 < n) (he : n%2=1) :
    ValleyNearPairing (SimpleGraph.pathGraph n) (pathFirst hp) := by
  have hn : n=2*(n/2)+1 := by omega
  revert hp
  rw [hn]
  intro hp
  exact valleyOddPathNearPairing (n/2)

def valleyPlantJunctionNear (R : ChainRoot) (P : ValleyPerfectPairing R.graph)
    (d : ℕ) (he : d%2=0) : ValleyNearPairing (plantJunction R d).graph (plantJunction R d).root :=
  P.addNear (valleyOddPathNearPairing_of_odd (d+1) (by omega) (by omega)) R.root

noncomputable def valleyTrunkInteriorPerfect (R : ChainRoot)
    (P : ValleyNearPairing R.graph R.root) (length : ℕ) (hp : 1 < length)
    (he : length%2=0) : ValleyPerfectPairing (trunkInterior R length hp).graph :=
  P.bridge (valleyOddPathNearPairing_of_odd (length-1) (by omega) (by omega))

noncomputable def valleyExtendTrunkNear (R : ChainRoot)
    (P : ValleyNearPairing R.graph R.root) (s : TrunkArmStep)
    (hc : s.trunkLength%2=0) (hs : s.sideLength%2=0) :
    ValleyNearPairing (extendTrunk R s).graph (extendTrunk R s).root := by
  have hp := s.trunkPositive
  have hn : s.trunkLength≠1 := by omega
  rw [extendTrunk, dif_neg hn]
  exact valleyPlantJunctionNear _ (valleyTrunkInteriorPerfect R P s.trunkLength (by omega) hc)
    s.sideLength hs

noncomputable def valleyPrescribedTrunkNear (R : ChainRoot)
    (P : ValleyNearPairing R.graph R.root) (ss : List TrunkArmStep)
    (he : ∀ s ∈ ss, s.trunkLength%2=0 ∧ s.sideLength%2=0) :
    ValleyNearPairing (prescribedTrunk R ss).graph (prescribedTrunk R ss).root := by
  induction ss generalizing R with
  | nil => exact P
  | cons s ss ih =>
    have hs := he s (by simp)
    exact ih (extendTrunk R s) (valleyExtendTrunkNear R P s hs.1 hs.2)
      (fun t ht => he t (by simp [ht]))

/-- Explicit perfect matching of the even-piece quotient, with its unique
odd edge-length group chosen as the right exterior. It is independent of the
alpha construction and therefore establishes balance rather than assuming it. -/
noncomputable def valleyTrunkExteriorsPerfect (d left right : ℕ)
    (hl : 0 < left) (hr : 0 < right) (ss : List TrunkArmStep)
    (hd : d%2=0) (hleft : left%2=0) (hright : right%2=1)
    (he : ∀ s ∈ ss, s.trunkLength%2=0 ∧ s.sideLength%2=0) :
    ValleyPerfectPairing (attachExterior
      (prescribedTrunk (plantJunction (initialExterior left hl) d) ss) right hr).graph := by
  have P : ValleyPerfectPairing (initialExterior left hl).graph :=
    valleyEvenPathPairing_of_even left hleft
  have Q := valleyPlantJunctionNear (initialExterior left hl) P d hd
  have T := valleyPrescribedTrunkNear (plantJunction (initialExterior left hl) d) Q ss he
  exact T.bridge (valleyOddPathNearPairing_of_odd right hr hright)

/-- Every actual alpha indexing of this quotient has exactly equal classes. -/
theorem valley_trunk_exteriors_alpha_balance (d left right : ℕ)
    (hl : 0 < left) (hr : 0 < right) (ss : List TrunkArmStep)
    (hd : d%2=0) (hleft : left%2=0) (hright : right%2=1)
    (he : ∀ s ∈ ss, s.trunkLength%2=0 ∧ s.sideLength%2=0)
    {a b : ℕ} (F : AlphaIndexing (attachExterior
      (prescribedTrunk (plantJunction (initialExterior left hl) d) ss) right hr).graph a b) : a=b :=
  (valleyTrunkExteriorsPerfect d left right hl hr ss hd hleft hright he).alpha_balance F

/-- The separating cut of every alpha labeling is exactly the midpoint,
proved from the matching rather than postulated by the assembly interface. -/
theorem ValleyPerfectPairing.alpha_midpoint {V : Type} {G : SimpleGraph V}
    (P : ValleyPerfectPairing G) {n : ℕ} (F : AlphaLabeling G n) :
    2*F.cut=n+1 ∧ F.cut=(n+1)/2 := by
  have hh := P.alpha_balance F.toAlphaIndexing
  have hb := F.cut_le
  constructor <;> omega

/-- Complete largest-scale finite-trunk conclusion: uniformly bounded errors
from positive real valley data yield actual midpoint-cut alpha labelings at
all sufficiently large scales. Even groups and one odd right exterior give
the matching needed for balance. The abstract host-to-trunk isomorphism is a
separate question; no such isomorphism is hidden in this statement. -/
theorem real_valley_eventual_balanced_quotient (h : ℝ) (hs : List ℝ) (m c : ℕ)
    (hv : RealValleyWidths h hs) (hp : ∀ a ∈ h :: hs, 0 < a) :
    ∃ N : ℕ, ∀ D ≥ N, ∀ (d left right r : ℕ) (hl : 0 < left) (hr : 0 < right)
      (ss : List TrunkArmStep),
      List.Forall₂ (fun (a : ℝ) (k : ℕ) => 0 ≤ a ∧ |(D:ℝ)*a-k| ≤ c)
        (h :: hs) (d/2 :: (ss.map (fun s => s.sideLength/2) ++ [r])) →
      TrunkHalfSlackGuards m ss →
      d/2 ≤ (left+1)/2+m → r ≤ (right+1)/2+m →
      d%2=0 → left%2=0 → right%2=1 →
      (∀ s ∈ ss, s.trunkLength%2=0 ∧ s.sideLength%2=0) →
      ∃ n : ℕ, ∃ F : AlphaLabeling (attachExterior
        (prescribedTrunk (plantJunction (initialExterior left hl) d) ss) right hr).graph n,
        2*F.cut=n+1 ∧ F.cut=(n+1)/2 := by
  obtain ⟨N,hN⟩ := real_valley_eventual_robust_exteriors h hs m c hv hp
  refine ⟨N,?_⟩
  intro D hD d left right r hl hr ss he hg hleft hright hd hlpar hrpar hpar
  obtain ⟨n,⟨F⟩⟩ := hN D hD d left right r hl hr ss he hg hleft hright
  refine ⟨n,F,?_⟩
  exact (valleyTrunkExteriorsPerfect d left right hl hr ss hd hlpar hrpar hpar).alpha_midpoint F

end ExactPath
