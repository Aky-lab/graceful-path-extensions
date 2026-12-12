import ExactPath.GeneralPacketCompoundPort

namespace ExactPath.QuotientPacket

universe u

/-- Harmless width casts retain every vertex, edge and numerical local index. -/
def rewidthIndexing {V : Type u} {G : SimpleGraph V} {a b a' b' : ℕ}
    (F : AlphaIndexing G a b) (ha : a=a') (hb : b=b') : AlphaIndexing G a' b' := by
  subst a'; subst b'; exact F

@[simp] theorem rewidthIndexing_color {V : Type u} {G : SimpleGraph V} {a b a' b' : ℕ}
    (F : AlphaIndexing G a b) (ha : a=a') (hb : b=b') (v : V) :
    ((rewidthIndexing F ha hb).vertex v).isLeft=(F.vertex v).isLeft := by
  subst a'; subst b'; rfl

@[simp] theorem rewidthIndexing_coordinate {V : Type u} {G : SimpleGraph V} {a b a' b' : ℕ}
    (F : AlphaIndexing G a b) (ha : a=a') (hb : b=b') (v : V) :
    physicalIndex ((rewidthIndexing F ha hb).vertex v)=physicalIndex (F.vertex v) := by
  subst a'; subst b'; rfl

variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

abbrev CompoundPort (V : Type u) := Unit ⊕ V

def compoundVertex (r : V) (t : ℕ) (hp : 0<2*t) : CompoundPort V → V ⊕ Fin (2*t)
  | .inl _ => pendantTip (2*t) hp
  | .inr v => .inl v

def compoundSame (f : AlphaLabeling G n) (r : V) : CompoundPort V → Bool
  | .inl _ => true
  | .inr v => decide (f.low v ↔ f.low r)

def compoundBand (f : AlphaLabeling G n) (r : V) (low : Bool) (p : CompoundPort V) : Bool :=
  if compoundSame f r p then low else !low

def compoundWidth (f : AlphaLabeling G n) (r : V) (t : ℕ) : CompoundPort V → ℕ
  | .inl _ => f.classSize r+t
  | .inr v => f.classSize v+t

def compoundCut (f : AlphaLabeling G n) (r : V) (t : ℕ) (low : Bool) : ℕ :=
  if low then f.classSize r+t else n+2*t+1-(f.classSize r+t)

structure CompoundState (f : AlphaLabeling G n) (r : V) (t : ℕ) (hp : 0<2*t) (low : Bool) where
  labeling : AlphaLabeling (pendantGraph G r (2*t)) (n+2*t)
  cut : labeling.cut=compoundCut f r t low
  entry_color : labeling.low (pendantTip (2*t) hp) ↔ low=true
  old_color : ∀ v,(labeling.low (.inl v) ↔ low=true) ↔ (f.low v ↔ f.low r)

namespace CompoundState
variable {f : AlphaLabeling G n} {r : V} {t : ℕ} {hp : 0<2*t} {low : Bool}

def indexing (F : CompoundState f r t hp low) :
    AlphaIndexing (pendantGraph G r (2*t)) (compoundCut f r t low)
      (n+2*t+1-compoundCut f r t low) :=
  rewidthIndexing F.labeling.toAlphaIndexing F.cut (congrArg (fun x => n+2*t+1-x) F.cut)

def coord (F : CompoundState f r t hp low) (p : CompoundPort V) : ℕ :=
  physicalIndex (F.indexing.vertex (compoundVertex r t hp p))

 theorem color (F : CompoundState f r t hp low) (p : CompoundPort V) :
    (F.indexing.vertex (compoundVertex r t hp p)).isLeft=compoundBand f r low p := by
  simp only [indexing,rewidthIndexing_color]
  have hl := F.labeling.toAlphaIndexing_isLeft (compoundVertex r t hp p)
  cases p with
  | inl x =>
    have hh := F.entry_color
    dsimp [compoundVertex,compoundBand,compoundSame] at hl ⊢
    cases low <;> cases hc : (F.labeling.toAlphaIndexing.vertex (pendantTip (2*t) hp)).isLeft <;> simp_all
  | inr v =>
    have hh := F.old_color v
    dsimp [compoundVertex,compoundBand,compoundSame] at hl ⊢
    by_cases hv : f.low v <;> by_cases hr : f.low r <;>
      cases low <;> cases hc : (F.labeling.toAlphaIndexing.vertex (.inl v)).isLeft <;> simp_all

 theorem width (F : CompoundState f r t hp low) (p : CompoundPort V) :
    F.labeling.classSize (compoundVertex r t hp p)=compoundWidth f r t p := by
  have hseed := f.cut_le
  have hnew := F.labeling.cut_le
  have hcut := F.cut
  cases p with
  | inl x =>
    have hl := F.entry_color
    dsimp [compoundVertex,compoundWidth,compoundCut] at *
    change (if F.labeling.low (pendantTip (2*t) hp) then F.labeling.cut else n+2*t+1-F.labeling.cut)=_
    have hs : f.classSize r≤n+1 := by unfold AlphaLabeling.classSize; split_ifs <;> omega
    cases low <;> simp_all <;> omega
  | inr v =>
    have hl := F.old_color v
    dsimp [compoundVertex,compoundWidth,compoundCut] at *
    change (if F.labeling.low (.inl v) then F.labeling.cut else n+2*t+1-F.labeling.cut)=f.classSize v+t
    have hsv : f.classSize v=(if f.low v then f.cut else n+1-f.cut) := rfl
    have hsr : f.classSize r=(if f.low r then f.cut else n+1-f.cut) := rfl
    by_cases hv : f.low v <;> by_cases hr : f.low r <;> cases low <;>
      simp_all <;> omega

 theorem coord_margin (F : CompoundState f r t hp low) (p : CompoundPort V) :
    margin (compoundWidth f r t p) (F.coord p)=
      (F.labeling.margin (compoundVertex r t hp p) : ℤ) := by
  unfold coord indexing
  rw [rewidthIndexing_coordinate,← F.width p,← indexing_bandWidth]
  exact indexing_margin F.labeling _

 theorem realize (f : AlphaLabeling G n) (hG : G.Connected) (r : V)
    (t c x : ℕ) (hp : 0<2*t) (hn : n+1≤c) (low : Bool)
    (hx : x<f.classSize r+t)
    (hm : (c : ℤ)≤margin (f.classSize r+t) x)
    (hroom : 2*margin (f.classSize r+t) x+2*c<(f.classSize r+t : ℕ)-1) :
    ∃ F : CompoundState f r t hp low,F.coord (.inl ())=x ∧
      ∀ p,|margin (compoundWidth f r t p) (F.coord p)-margin (f.classSize r+t) x|≤c := by
  obtain ⟨hp',F,hl,hcut,_,hcoord,hmarg,hcolor⟩ :=
    exists_compound_physical_port_colors f hG r t x c hn low hx hm hroom
  let state : CompoundState f r t hp low := ⟨F,hcut,hl,hcolor⟩
  have hc : state.coord (.inl ())=x := by
    simpa only [coord,indexing,rewidthIndexing_coordinate,compoundVertex] using hcoord
  refine ⟨state,hc,?_⟩
  intro p
  cases p with
  | inl q =>
    cases q
    rw [hc]
    simp [compoundWidth]
  | inr v =>
    have hh := hmarg v
    rw [indexing_margin] at hh
    rw [state.coord_margin]
    exact hh


end CompoundState
end ExactPath.QuotientPacket
