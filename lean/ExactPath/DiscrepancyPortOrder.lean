import ExactPath.DiscrepancyConnector
import ExactPath.PhysicalBlockPrefixes
import ExactPath.PhysicalBlockGeometry
import Mathlib.Data.List.NodupEquivFin

namespace ExactPath.Discrepancy

/-- Every nondistinguished depth has the exact alternating signed error,
not just a bound on its prefix sums. -/
theorem signedPairs_get_error {α : Type*} (g : α → ℝ)
    (ps : List (α × α)) (r : List α) (hr : r.length≤1)
    (k : ℕ) (hk : k < (flattenPairs ps++r).length) :
    let q := flattenPairs (ps.map (fun p => ((p.1,-g p.1),(p.2,g p.2)))) ++
      r.map (fun b => (b,-g b))
    ∃ hq : k<q.length,
      (q[k]).2 = if k%2=0 then -g (q[k]).1 else g (q[k]).1 := by
  induction ps generalizing k with
  | nil =>
    cases r with
    | nil => simp at hk
    | cons a r =>
      have he : r=[] := by simpa using hr
      subst r
      have he : k=0 := by simpa using hk
      subst k
      simp [flattenPairs]
  | cons p ps ih =>
    cases k with
    | zero => simp [flattenPairs]
    | succ k =>
      cases k with
      | zero => simp [flattenPairs]
      | succ k =>
        have hk' : k<(flattenPairs ps++r).length := by simpa [flattenPairs] using hk
        obtain ⟨hq,he⟩ := ih k hk'
        refine ⟨by simpa [flattenPairs] using Nat.add_lt_add_right hq 2,?_⟩
        have hm : (k+1+1)%2=k%2 := by omega
        simpa [flattenPairs,hm] using he

theorem signedPieces_get_error {α : Type*} (a : α) (e₀ : ℝ) (g : α → ℝ)
    (ps : List (α × α)) (r : List α) (hr : r.length≤1)
    (i : Fin (signedPieces a e₀ g ps r).length) (hi : 0 < i.val) :
    ((signedPieces a e₀ g ps r).get i).2 =
      if i.val%2=0 then g ((signedPieces a e₀ g ps r).get i).1
      else -g ((signedPieces a e₀ g ps r).get i).1 := by
  have hlen : (signedPieces a e₀ g ps r).length = 1+(flattenPairs ps++r).length := by
    have hh := congrArg List.length (signedPieces_ids a e₀ g ps r)
    simpa only [List.length_map,List.length_cons,Nat.add_comm] using hh
  rcases i with ⟨k,hk⟩
  cases k with
  | zero => simp at hi
  | succ k =>
    have hk' : k < (flattenPairs ps++r).length := by omega
    obtain ⟨hq,he⟩ := signedPairs_get_error g ps r hr k hk'
    simp only [List.get_eq_getElem,signedPieces,List.getElem_cons_succ]
    by_cases hm : k%2=0
    · rw [if_pos hm] at he
      have hm' : (k+1)%2≠0 := by omega
      simpa only [if_neg hm'] using he
    · rw [if_neg hm] at he
      have hm' : (k+1)%2=0 := by omega
      simpa only [if_pos hm'] using he

/-- Index a signed piece list by physical depth without losing identities. -/
def depthPiece {α : Type*} (q : List (α × ℝ)) (i : Fin q.length) : α :=
  (q.get i).1

def depthError {α : Type*} (q : List (α × ℝ)) (i : Fin q.length) : ℝ :=
  (q.get i).2

@[simp] theorem ofFn_depthPiece {α : Type*} (q : List (α × ℝ)) :
    List.ofFn (depthPiece q)=q.map Prod.fst := by
  change List.ofFn (Prod.fst ∘ q.get)=_
  rw [← List.map_ofFn, List.ofFn_get]

@[simp] theorem ofFn_depthError {α : Type*} (q : List (α × ℝ)) :
    List.ofFn (depthError q)=q.map Prod.snd := by
  change List.ofFn (Prod.snd ∘ q.get)=_
  rw [← List.map_ofFn, List.ofFn_get]

/-- A permutation of an enumeration supplies an actual piece-identity bijection. -/
noncomputable def depthPieceEquiv {α : Type*} (q : List (α × ℝ))
    (hn : (q.map Prod.fst).Nodup) (hall : ∀ a : α, a ∈ q.map Prod.fst) :
    Fin q.length ≃ α := by
  classical
  exact (finCongr (List.length_map (f := Prod.fst)).symm).trans
    (List.Nodup.getEquivOfForallMemList (q.map Prod.fst) hn hall)

@[simp] theorem depthPieceEquiv_apply {α : Type*} (q : List (α × ℝ))
    (hn : (q.map Prod.fst).Nodup) (hall : ∀ a : α, a ∈ q.map Prod.fst)
    (i : Fin q.length) : depthPieceEquiv q hn hall i=depthPiece q i := by
  classical
  simp [depthPieceEquiv,List.Nodup.getEquivOfForallMemList,depthPiece]

/-- The ordered Fin-indexed data give the same literal physical block list. -/
theorem physicalBlocks_depth {α : Type*} (w : α → ℝ) (q : List (α × ℝ)) :
    physicalBlocks (fun i => w (depthPiece q i)) (depthError q) (List.ofFn id) =
      physicalBlocks (fun p : α × ℝ => w p.1) Prod.snd q := by
  conv_rhs => rw [← List.ofFn_get q]
  simp only [physicalBlocks,depthPiece,depthError,List.map_ofFn,List.map_reverse]
  rfl

/-- Finite identity-preserving form of the connector-order construction.
It supplies an actual depth bijection and the exact alternating signs. -/
theorem exists_indexed_connector_order {α : Type*} (w g : α → ℝ) (a : α) (l : List α)
    (hn : (a::l).Nodup) (hall : ∀ x : α,x∈a::l)
    (lo hi c e₀ : ℝ)
    (hlo : ∀ x∈a::l,lo≤w x) (hhi : ∀ x∈a::l,w x≤hi)
    (hc : 0≤c) (he : |e₀|≤c) (hg : ∀ x∈l,|g x|≤c/2) :
    ∃ q : List (α × ℝ), ∃ e : Fin q.length ≃ α,
      q.length=l.length+1 ∧
      (∀ i,e i=depthPiece q i) ∧ q.head?=some (a,e₀) ∧
      (∀ i : Fin q.length,0 < i.val → depthError q i=
        if i.val%2=0 then g (e i) else -g (e i)) ∧
      (∀ t,t≤q.length →
        |prefixSum id (physicalBlocks (fun i => w (e i)) (depthError q) (List.ofFn id)) (2*t)-
          vacancy (fun p : α × ℝ => w p.1) q t|≤boundaryAllowance (hi-lo) c ∧
        |prefixSum id (physicalBlocks (fun i => w (e i)) (depthError q) (List.ofFn id)).reverse (2*t)-
          vacancy (fun p : α × ℝ => w p.1) q t|≤boundaryAllowance (hi-lo) c) := by
  obtain ⟨μ,q,hμlo,hμhi,hperm,hhead,⟨ps,r,hr,hq⟩,hp,ht,he',hb⟩ :=
    exists_connector_order w g a l lo hi c e₀ hlo hhi hc he hg
  have hqn : (q.map Prod.fst).Nodup := hperm.nodup_iff.mpr hn
  have hqa : ∀ x : α,x∈q.map Prod.fst := fun x => hperm.mem_iff.mpr (hall x)
  let e := depthPieceEquiv q hqn hqa
  have hpiece : ∀ i,e i=depthPiece q i := depthPieceEquiv_apply q hqn hqa
  refine ⟨q,e,?_,hpiece,hhead,?_,?_⟩
  · have hh := hperm.length_eq
    simpa only [List.length_map,List.length_cons] using hh
  · intro i hi
    rw [hpiece]
    subst q
    exact signedPieces_get_error a e₀ g ps r hr i hi
  · intro t ht'
    have hw : (fun i => w (e i))=(fun i => w (depthPiece q i)) := by
      funext i
      rw [hpiece]
    rw [hw,physicalBlocks_depth]
    exact hb t ht'

/-- The desired incoming-tip band, fixed before any margin is chosen. -/
def tipLow (depth : ℕ) (parentLow : Bool) : Bool :=
  if depth%2=0 then parentLow else !parentLow

/-- Signed marked-class deviation, fixed per piece before ordering. -/
noncomputable def markedError (marked other : ℕ) (parentLow : Bool) : ℝ :=
  if parentLow then ((marked : ℝ)-(other : ℝ))/2 else ((other : ℝ)-(marked : ℝ))/2

/-- The left band's exact width equals half the order plus alternating error.
This proves the sign convention is compatible with the required parent band. -/
theorem tipLow_width_error (depth marked other : ℕ) (parentLow : Bool) :
    ((if tipLow depth parentLow then marked else other : ℕ) : ℝ) =
      ((marked : ℝ)+(other : ℝ))/2 +
        (if depth%2=0 then markedError marked other parentLow
          else -markedError marked other parentLow) := by
  unfold tipLow markedError
  cases parentLow <;> by_cases hp : depth%2=0 <;> simp [hp] <;> ring

/-- The other band has exactly the opposite error. -/
theorem tipLow_other_width_error (depth marked other : ℕ) (parentLow : Bool) :
    ((if tipLow depth parentLow then other else marked : ℕ) : ℝ) =
      ((marked : ℝ)+(other : ℝ))/2 -
        (if depth%2=0 then markedError marked other parentLow
          else -markedError marked other parentLow) := by
  unfold tipLow markedError
  cases parentLow <;> by_cases hp : depth%2=0 <;> simp [hp] <;> ring

/-- Natural band widths defined before choosing any local port labeling. -/
def orderedLeft {α : Type*} (marked other : α → ℕ) (side : α → Bool)
    (q : List (α × ℝ)) (i : Fin q.length) : ℕ :=
  if i.val=0 then marked (depthPiece q i)
  else if tipLow i.val (side (depthPiece q i)) then marked (depthPiece q i)
    else other (depthPiece q i)

def orderedRight {α : Type*} (marked other : α → ℕ) (side : α → Bool)
    (q : List (α × ℝ)) (i : Fin q.length) : ℕ :=
  if i.val=0 then other (depthPiece q i)
  else if tipLow i.val (side (depthPiece q i)) then other (depthPiece q i)
    else marked (depthPiece q i)

theorem signed_order_left_cast {α : Type*} (marked other : α → ℕ) (side : α → Bool)
    (a : α) (ps : List (α × α)) (r : List α) (hr : r.length≤1) :
    let q := signedPieces a (((marked a : ℝ)-(other a : ℝ))/2)
      (fun x => markedError (marked x) (other x) (side x)) ps r
    ∀ i : Fin q.length, (orderedLeft marked other side q i : ℝ)=
      ((marked (depthPiece q i) : ℝ)+(other (depthPiece q i) : ℝ))/2+depthError q i := by
  intro q i
  by_cases hi : i.val=0
  · simp [orderedLeft,depthPiece,depthError,q,signedPieces,hi]
    ring
  · have he := signedPieces_get_error a (((marked a : ℝ)-(other a : ℝ))/2)
      (fun x => markedError (marked x) (other x) (side x)) ps r hr i (by omega)
    change depthError q i = _ at he
    unfold orderedLeft
    rw [if_neg hi,he]
    exact tipLow_width_error i.val _ _ _

theorem signed_order_right_cast {α : Type*} (marked other : α → ℕ) (side : α → Bool)
    (a : α) (ps : List (α × α)) (r : List α) (hr : r.length≤1) :
    let q := signedPieces a (((marked a : ℝ)-(other a : ℝ))/2)
      (fun x => markedError (marked x) (other x) (side x)) ps r
    ∀ i : Fin q.length, (orderedRight marked other side q i : ℝ)=
      ((marked (depthPiece q i) : ℝ)+(other (depthPiece q i) : ℝ))/2-depthError q i := by
  intro q i
  by_cases hi : i.val=0
  · simp [orderedRight,depthPiece,depthError,q,signedPieces,hi]
    ring
  · have he := signedPieces_get_error a (((marked a : ℝ)-(other a : ℝ))/2)
      (fun x => markedError (marked x) (other x) (side x)) ps r hr i (by omega)
    change depthError q i = _ at he
    unfold orderedRight
    rw [if_neg hi,he]
    exact tipLow_other_width_error i.val _ _ _

theorem signed_order_physical {α : Type*} (marked other : α → ℕ) (side : α → Bool)
    (a : α) (ps : List (α × α)) (r : List α) (hr : r.length≤1) :
    let q := signedPieces a (((marked a : ℝ)-(other a : ℝ))/2)
      (fun x => markedError (marked x) (other x) (side x)) ps r
    (NestedPacket.physicalWidths (orderedLeft marked other side q)
      (orderedRight marked other side q)).map (fun n : ℕ => (n : ℝ)) =
      physicalBlocks (fun p : α × ℝ => ((marked p.1 : ℝ)+(other p.1 : ℝ))/2) Prod.snd q := by
  intro q
  rw [← physicalBlocks_depth (fun x => ((marked x : ℝ)+(other x : ℝ))/2) q]
  have hl := signed_order_left_cast marked other side a ps r hr
  have hr' := signed_order_right_cast marked other side a ps r hr
  unfold NestedPacket.physicalWidths physicalBlocks
  simp only [List.map_append,List.map_reverse,List.map_ofFn]
  congr 1
  · apply congrArg List.ofFn
    funext i
    exact hl i
  · congr 1
    apply congrArg List.ofFn
    funext i
    exact hr' i

end ExactPath.Discrepancy
