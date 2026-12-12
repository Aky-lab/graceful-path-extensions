import ExactPath.QuotientPacketPath

namespace ExactPath.QuotientPacket

/-- Fixed band membership of either endpoint, before its internal order is chosen. -/
def tipBand (n : ℕ) (firstLow first : Bool) : Bool :=
  if first then firstLow else if n%2=1 then firstLow else !firstLow

 theorem path_tip_color {n a b : ℕ} (hn : 0<n)
    (F : AlphaIndexing (SimpleGraph.pathGraph n) a b) (p : Bool) :
    (F.vertex (pathTip n hn p)).isLeft =
      tipBand n (F.vertex (pathFirst hn)).isLeft p := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  cases p with
  | true => rfl
  | false =>
    change (F.vertex (Fin.last m)).isLeft =
      if (m+1)%2=1 then (F.vertex 0).isLeft else !(F.vertex 0).isLeft
    cases hc : (F.vertex 0).isLeft with
    | true =>
      have hp := alpha_path_color_parity F hc (Fin.last m)
      simpa [hc,show ((m+1)%2=1) ↔ m%2=0 by omega] using hp
    | false =>
      have hs : (F.swapClasses.vertex 0).isLeft=true := by simp [hc]
      have hp := alpha_path_color_parity F.swapClasses hs (Fin.last m)
      simp only [swapClasses_color,Fin.val_last] at hp
      cases h : (F.vertex (Fin.last m)).isLeft <;>
        simp_all [show ((m+1)%2=1) ↔ m%2=0 by omega]

 theorem tipBand_injective (n : ℕ) (p : Bool) :
    Function.Injective (fun b => tipBand n b p) := by
  intro b c h
  cases p <;> cases b <;> cases c <;> simp_all [tipBand]

/-- Fixed band sizes and bipartition, with only the internal alpha order variable. -/
structure PathState (n : ℕ) (hn : 0<n) (firstLow : Bool) where
  indexing : AlphaIndexing (SimpleGraph.pathGraph n)
    (if firstLow then (n+1)/2 else n/2) (if firstLow then n/2 else (n+1)/2)
  first_color : (indexing.vertex (pathFirst hn)).isLeft=firstLow

namespace PathState

variable {n : ℕ} {hn : 0<n} {firstLow : Bool}

def coord (F : PathState n hn firstLow) (p : Bool) : ℕ :=
  physicalIndex (F.indexing.vertex (pathTip n hn p))

 theorem color (F : PathState n hn firstLow) (p : Bool) :
    (F.indexing.vertex (pathTip n hn p)).isLeft=tipBand n firstLow p := by
  rw [path_tip_color,F.first_color]

 theorem width (F : PathState n hn firstLow) (p : Bool) :
    bandWidth (F.indexing.vertex (pathTip n hn p))=(n+1)/2 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have hh := path_endpoint_widths F.indexing
  cases p with
  | false => exact hh.2
  | true => exact hh.1

 theorem equal_margin (F : PathState n hn firstLow) (p q : Bool) :
    margin ((n+1)/2) (F.coord p)=margin ((n+1)/2) (F.coord q) := by
  have hh := path_endpoint_margin_pos hn F.indexing
  have hfirst := F.width true
  have hlast := F.width false
  simp only [pathTip,if_true,Bool.false_eq_true,if_false] at hfirst hlast
  rw [hfirst,hlast] at hh
  cases p <;> cases q <;> try rfl
  · exact hh.symm
  · exact hh

/-- Local realizer needed by the rooted robust propagation theorem. Class
membership and widths stay fixed while any selected endpoint is prescribed. -/
 theorem realize (n t : ℕ) (hn : 0<n) (firstLow p : Bool)
    (ht : t<(n+1)/2) (hmid : 2*t≠(n+1)/2-1) :
    ∃ F : PathState n hn firstLow, F.coord p=t ∧
      ∀ q, margin ((n+1)/2) (F.coord q)=margin ((n+1)/2) t := by
  have hsize : (if tipBand n firstLow p then (n+1)/2 else n/2) =
      (if firstLow then (n+1)/2 else n/2) ∧
      (if tipBand n firstLow p then n/2 else (n+1)/2) =
      (if firstLow then n/2 else (n+1)/2) := by
    cases p <;> cases firstLow <;> simp only [tipBand,Bool.false_eq_true,if_false,if_true]
    all_goals first | trivial | (split_ifs <;> simp_all <;> omega)
  have hex := exists_path_tip_physical n t hn ht hmid (tipBand n firstLow p) p
  rw [hsize.1,hsize.2] at hex
  obtain ⟨F,hcolor,hcoord,_⟩ := hex
  have hfirst : (F.vertex (pathFirst hn)).isLeft=firstLow := by
    apply tipBand_injective n p
    dsimp only
    rw [← path_tip_color hn F p]
    exact hcolor
  let state : PathState n hn firstLow := ⟨F,hfirst⟩
  have hc : state.coord p=t := hcoord
  refine ⟨state,hc,?_⟩
  intro q
  rw [← hc]
  exact state.equal_margin q p

end PathState
end ExactPath.QuotientPacket
