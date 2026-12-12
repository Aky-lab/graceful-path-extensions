import ExactPath.PathPacketFeasibility
import ExactPath.QuotientPacketRootedPorts
import ExactPath.QuotientPacketIndexedPacking

namespace ExactPath.QuotientPacket
open scoped BigOperators

/-- Earlier physical bands contain only smaller actual vertex ranks. -/
theorem physicalBlock_rank_lt {n : ℕ} (a b : Fin n → ℕ)
    (i j : Fin n) (x : Fin (a i) ⊕ Fin (b i)) (y : Fin (a j) ⊕ Fin (b j))
    (h : physicalBlock i x < physicalBlock j y) :
    (NestedPacket.rank a b ⟨i,x⟩).val < (NestedPacket.rank a b ⟨j,y⟩).val := by
  have hp (w : Fin n → ℕ) (i j : Fin n) (hij : i<j) :
      NestedPacket.blockPrefix w i+w i≤NestedPacket.blockPrefix w j := by
    rw [← NestedPacket.take_sum_succ_blockPrefix,← NestedPacket.take_sum_eq_blockPrefix]
    exact prefix_sum_mono _ (by exact hij)
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      have hh : i<j := h
      rw [NestedPacket.rank_low,NestedPacket.rank_low]
      have := hp a i j hh
      have := x.isLt
      omega
    | inr y =>
      rw [NestedPacket.rank_low,NestedPacket.rank_high]
      have := NestedPacket.prefix_block_le a i
      have := NestedPacket.prefix_block_le b j
      have := x.isLt
      have := y.isLt
      omega
  | inr x =>
    cases y with
    | inl y =>
      have := i.isLt
      have := j.isLt
      simp only [physicalBlock,Sum.isLeft_inl,Sum.isLeft_inr,if_true,
        Bool.false_eq_true,if_false] at h
      omega
    | inr y =>
      have hi := i.isLt
      have hj := j.isLt
      have hh : j < i := by
        simp only [physicalBlock,Sum.isLeft_inr,Bool.false_eq_true,if_false] at h
        omega
      rw [NestedPacket.rank_high,NestedPacket.rank_high]
      have := hp b j i hh
      have := NestedPacket.prefix_block_le b i
      have := x.isLt
      have := y.isLt
      omega

theorem blockAt_packet_injective {n : ℕ} (i j : Fin n) (p q : Bool)
    (h : blockAt i p=blockAt j q) : i=j := by
  have := i.isLt
  have := j.isLt
  apply Fin.ext
  cases p <;> cases q <;> simp only [blockAt,if_true,Bool.false_eq_true,if_false] at h <;> omega

variable {h : ℕ} {Q : SimpleGraph (Fin (h+1))} {r : Fin (h+1)}

/-- A fully prescribed nested complementary two-band scheme. The vacancy
assignment is an arbitrary bijection, not necessarily induced by graceful
quotient labels; endpoint bands need not have equal parity. -/
structure NestedPathScheme (E : RootedEdgeEncoding Q r) where
  order : Fin (h+1) → ℕ
  order_ge_two : ∀ i,2≤order i
  firstLow : Fin (h+1) → Bool
  entry : Fin (h+1) → Bool
  exitPort : ∀ i,i≠r → Bool
  assignment : Q.edgeSet ≃ Fin h

namespace NestedPathScheme
variable {E : RootedEdgeEncoding Q r} (S : NestedPathScheme E)

def lowWidth (i : Fin (h+1)) : ℕ :=
  if S.firstLow i then (S.order i+1)/2 else S.order i/2

def highWidth (i : Fin (h+1)) : ℕ :=
  if S.firstLow i then S.order i/2 else (S.order i+1)/2

theorem width_sum (i : Fin (h+1)) : S.lowWidth i+S.highWidth i=S.order i := by
  dsimp [lowWidth,highWidth]
  split_ifs <;> omega

def block (i : Fin (h+1)) (p : Bool) : ℕ :=
  blockAt i (tipBand (S.order i) (S.firstLow i) p)

def start (i : Fin (h+1)) (p : Bool) : ℕ :=
  ((NestedPacket.physicalWidths S.lowWidth S.highWidth).take (S.block i p)).sum

def vacancy (e : Q.edgeSet) : ℕ :=
  NestedPacket.innerOrder S.order (S.assignment e).castSucc

/-- All starts are actual prefix sums and all vacant lengths are actual inner
packet orders. The sign is forced by the order of the two physical bands. -/
def toScheme : PathPacketScheme E where
  order := S.order
  order_ge_two := S.order_ge_two
  firstLow := S.firstLow
  entry := S.entry
  exitPort := S.exitPort
  start := S.start
  vacancy i hi := S.vacancy (E.edge ⟨i,hi⟩)
  forward i hi := decide (S.block (E.parent i) (S.exitPort i hi)<S.block i (S.entry i))

abbrev States := ∀ i, S.toScheme.State i

def indexings (F : S.States) (i : Fin (h+1)) :
    AlphaIndexing (SimpleGraph.pathGraph (S.order i)) (S.lowWidth i) (S.highWidth i) :=
  (F i).indexing

noncomputable def ports : Ports Q (fun i => Fin (S.order i)) :=
  rootedPorts E (fun i => Fin (S.order i))
    (fun i _ => pathTip (S.order i) (S.toScheme.order_pos i) (S.entry i))
    (fun i hi => pathTip (S.order (E.parent i)) (S.toScheme.order_pos (E.parent i))
      (S.exitPort i hi))

def portRank (F : S.States) (i : Fin (h+1)) (p : Bool) : ℕ :=
  (NestedPacket.vertexRank (S.indexings F)
    ⟨i,pathTip (S.order i) (S.toScheme.order_pos i) p⟩).val

theorem portRank_eq (F : S.States) (i : Fin (h+1)) (p : Bool) :
    S.portRank F i p=S.start i p+(F i).coord p := by
  change (NestedPacket.rank S.lowWidth S.highWidth
    ⟨i,(F i).indexing.vertex (pathTip (S.order i) (S.toScheme.order_pos i) p)⟩).val=_
  have hc := (F i).color p
  change ((F i).indexing.vertex (pathTip (S.order i) _ p)).isLeft=
    tipBand (S.order i) (S.firstLow i) p at hc
  rw [rank_physical_prefix,physicalBlock_eq_blockAt]
  simp only [toScheme] at hc ⊢
  erw [hc]
  rfl

theorem portRank_lt (F : S.States) (i j : Fin (h+1)) (p q : Bool)
    (hij : S.block i p<S.block j q) : S.portRank F i p<S.portRank F j q := by
  apply physicalBlock_rank_lt
  have hc := (F i).color p
  have hd := (F j).color q
  change ((S.indexings F i).vertex (pathTip (S.order i) _ p)).isLeft=_ at hc
  change ((S.indexings F j).vertex (pathTip (S.order j) _ q)).isLeft=_ at hd
  rw [physicalBlock_eq_blockAt,physicalBlock_eq_blockAt,hc,hd]
  exact hij

/-- Bridge constraints refer to literal ranks in the nested vertex bijection. -/
def Realizes (R : ℤ) (F : S.States) : Prop :=
  ((F r).coord (S.entry r):ℤ)=R ∧ ∀ e : Q.edgeSet,
    Nat.dist (NestedPacket.vertexRank (S.indexings F) (S.ports.left e)).val
      (NestedPacket.vertexRank (S.indexings F) (S.ports.right e)).val=S.vacancy e

def Feasible (R : ℤ) : Prop := ∃ F : S.States,S.Realizes R F

theorem realizes_iff (R : ℤ) (F : S.States) :
    S.Realizes R F ↔ S.toScheme.Realizes R F := by
  constructor
  · rintro ⟨hroot,hbridges⟩
    refine ⟨hroot,?_⟩
    intro i hi
    have hb := hbridges (E.edge ⟨i,hi⟩)
    simp only [ports,rootedPorts_left,rootedPorts_right] at hb
    change Nat.dist (S.portRank F (E.parent i) (S.exitPort i hi))
      (S.portRank F i (S.entry i))=S.vacancy (E.edge ⟨i,hi⟩) at hb
    have hn : S.block (E.parent i) (S.exitPort i hi)≠S.block i (S.entry i) := by
      intro he
      exact E.parent_ne hi (blockAt_packet_injective _ _ _ _ he)
    change ((F i).coord (S.entry i):ℤ)=((F (E.parent i)).coord (S.exitPort i hi):ℤ)+_
    dsimp only [PathPacketScheme.shift,toScheme]
    by_cases hd : S.block (E.parent i) (S.exitPort i hi)<S.block i (S.entry i)
    · have hr := S.portRank_lt F _ _ _ _ hd
      rw [S.portRank_eq,S.portRank_eq] at hb hr
      simp only [hd,decide_true,if_true]
      unfold Nat.dist at hb
      simp only [toScheme] at hb hr ⊢
      omega
    · have hr := S.portRank_lt F _ _ _ _ (show S.block i (S.entry i)<
          S.block (E.parent i) (S.exitPort i hi) by omega)
      rw [S.portRank_eq,S.portRank_eq] at hb hr
      simp only [hd,decide_false,Bool.false_eq_true,if_false]
      unfold Nat.dist at hb
      simp only [toScheme] at hb hr ⊢
      omega
  · intro hF
    refine ⟨hF.1,?_⟩
    intro e
    obtain ⟨⟨i,hi⟩,rfl⟩ := E.edge_surjective e
    simp only [ports,rootedPorts_left,rootedPorts_right]
    change Nat.dist (S.portRank F (E.parent i) (S.exitPort i hi))
      (S.portRank F i (S.entry i))=_
    apply Int.ofNat_inj.mp
    rw [nat_dist_cast,abs_sub_comm,S.portRank_eq,S.portRank_eq]
    simpa only [Nat.cast_add] using S.toScheme.realizes_bridge hF i hi

/-- Necessity and sufficiency for the exact prescribed nested construction,
including arbitrary vacancy assignments and both endpoint reuse patterns. -/
theorem feasible_iff (R : ℤ) : S.Feasible R ↔ ∀ i,
    IntEndpointAllowed (S.order i) (S.toScheme.coordinate R i) := by
  change (∃ F,S.Realizes R F) ↔ _
  simp_rw [S.realizes_iff]
  exact S.toScheme.feasible_iff R

/-- The exact test is a finite search through the root endpoint band. -/
theorem exists_feasible_iff_finite :
    (∃ R : ℤ,S.Feasible R) ↔ ∃ t : Fin ((S.order r+1)/2), ∀ i,
      IntEndpointAllowed (S.order i) (S.toScheme.coordinate (t.val:ℤ) i) := by
  constructor
  · rintro ⟨R,hR⟩
    have hh := (S.feasible_iff R).mp hR
    have hr := hh r
    rw [S.toScheme.coordinate_root] at hr
    have ht := Int.toNat_of_nonneg hr.1
    refine ⟨⟨R.toNat,by have := hr.2.1; omega⟩,?_⟩
    simpa only [ht] using hh
  · rintro ⟨t,ht⟩
    exact ⟨(t.val:ℤ),(S.feasible_iff _).mpr ht⟩

noncomputable def palette (F : S.States) :
    Edge Q (fun i => Fin (S.order i)) (fun i => SimpleGraph.pathGraph (S.order i)) ≃
      Fin ((∑ i, (S.lowWidth i+S.highWidth i))-1) :=
  ((Equiv.sigmaCongrRight fun i => (S.indexings F i).toAlphaLabeling.colors).sumCongr
    S.assignment).trans (NestedPacketPalette.paletteEquiv
      (fun i => S.lowWidth i+S.highWidth i) (fun i => (S.indexings F i).nonempty))

/-- The exact feasible scheme produces a graceful labeling of the original
packet graph. No graceful labeling of the quotient is required here. -/
noncomputable def gracefulLabeling {R : ℤ} (F : S.States) (hF : S.Realizes R F) :
    GracefulLabeling
      (graph Q (fun i => Fin (S.order i)) (fun i => SimpleGraph.pathGraph (S.order i)) S.ports)
      ((∑ i, (S.lowWidth i+S.highWidth i))-1) :=
  QuotientPacket.gracefulLabeling Q _ _ S.ports
    (NestedPacket.labelingRank (S.indexings F)) (S.palette F)
    (by intro i e; exact NestedPacket.internal_length (S.indexings F) i e)
    (by
      intro e
      change Nat.dist (NestedPacket.vertexRank (S.indexings F) (S.ports.left e)).val
        (NestedPacket.vertexRank (S.indexings F) (S.ports.right e)).val=
          NestedPacket.innerOrder (fun i => S.lowWidth i+S.highWidth i) (S.assignment e).castSucc-1+1
      simp_rw [S.width_sum]
      rw [hF.2 e]
      exact (Nat.sub_add_cancel (NestedPacketPalette.inner_positive S.order
        (fun i => by have := S.order_ge_two i; omega) (S.assignment e))).symm)

theorem graceful_of_feasible {R : ℤ} (hR : S.Feasible R) :
    Graceful (graph Q (fun i => Fin (S.order i))
      (fun i => SimpleGraph.pathGraph (S.order i)) S.ports) := by
  obtain ⟨F,hF⟩ := hR
  exact ⟨_,⟨S.gracefulLabeling F hF⟩⟩

end NestedPathScheme
end ExactPath.QuotientPacket
