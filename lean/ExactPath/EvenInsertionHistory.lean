import ExactPath.EvenInsertion
import ExactPath.EvenInsertionGraph

/-!
# Actual histories and the Euler-trail characterization

Each insertion retains the original-vertex embedding and a graph isomorphism
to the canonical graph of completed request IDs. A numerical history is lifted
constructively using the actual Cattell path and interval-joining theorems.
The resulting Euler iff characterizes only this insertion procedure. The
positive-even alpha-core corollary also produces the requested actual graph.
-/
namespace ExactPath.EvenInsertion
universe u v

/-- Original vertices retain their injective identity throughout insertion. -/
def extendEmbedding {V W : Type u} {b : ℕ} (e : V ↪ W) : V ↪ (Fin (2*b) ⊕ W) :=
  ⟨fun v => .inr (e v), fun _ _ h => e.injective (Sum.inr.inj h)⟩

/-- Identification of the current graph with exactly the completed requests. -/
structure Realization {V W : Type u} {ι : Type v} {b : ℕ} (G : SimpleGraph V) (parent : ι → V)
    (done : List ι) (C : Core b W) (e : V ↪ W) where
  iso : C.graph ≃g Pendant.partialGraph G parent (2*b) done
  original : ∀ v, iso (e v)=.inl v

namespace Realization
variable {V W : Type u} {ι : Type v} {b : ℕ} {G : SimpleGraph V} {parent : ι→V}
    {done : List ι} {C : Core b W} {e : V ↪ W}

/-- Lift the old graph identification without changing the new path positions. -/
noncomputable def bridgeIso (R : Realization G parent done C e) (i : ι) (hb : 0<b) :
    bridgeGraph (SimpleGraph.pathGraph (2*b)) C.graph (pathFirst (by omega)) (e (parent i)) ≃g
    bridgeGraph (SimpleGraph.pathGraph (2*b)) (Pendant.partialGraph G parent (2*b) done)
      (pathFirst (by omega)) (.inl (parent i)) where
  toEquiv := Equiv.sumCongr (Equiv.refl _) R.iso.toEquiv
  map_rel_iff' := by
    intro x y
    cases x with
    | inl x =>
      cases y with
      | inl y => simp
      | inr y =>
        simp only [Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inl, Sum.map_inr,
          bridgeGraph_adj_cross]
        rw [← R.original (parent i)]
        exact and_congr_right (fun _ => R.iso.toEquiv.injective.eq_iff)
    | inr x =>
      cases y with
      | inl y =>
        simp only [Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inl, Sum.map_inr,
          bridgeGraph_adj_cross']
        rw [← R.original (parent i)]
        exact and_congr_right (fun _ => R.iso.toEquiv.injective.eq_iff)
      | inr y =>
        simp only [Equiv.sumCongr_apply, Sum.map_inr, bridgeGraph_adj_inr]
        exact R.iso.map_rel_iff

/-- Inserting a fresh request adds exactly its own named path at its original parent. -/
noncomputable def next (R : Realization G parent done C e) (i : ι) (hi : i∉done)
    {hb : 0<b} (I : C.Insertion (e (parent i)) hb) :
    Realization G parent (i::done) I.next (extendEmbedding e) where
  iso := (R.bridgeIso i hb).trans (Pendant.insertIso G parent (2*b) (by omega) done i hi)
  original v := by
    change Pendant.insertIso G parent (2*b) (by omega) done i hi (.inr (R.iso (e v))) = .inl v
    rw [R.original]
    rfl

/-- An exhausted request set yields exactly the prescribed final graph. -/
theorem complete (R : Realization G parent done C e) (hall : ∀ i, i∈done) :
    (Pendant.graph G parent (2*b)).IsTree ∧ Graceful (Pendant.graph G parent (2*b)) := by
  let J := R.iso.trans (Pendant.completeIso G parent (2*b) done hall)
  exact ⟨(SimpleGraph.Iso.isTree_iff J).mp C.tree, ⟨C.edges, ⟨C.labeling.pullback J.symm⟩⟩⟩

end Realization

/-- An actual history retains every requested ID, inserts only fresh IDs, and
at every stage contains the actual graceful graph and its original-vertex embedding. -/
inductive History {V : Type u} {ι : Type v} {b : ℕ} (hb : 0<b) (G : SimpleGraph V)
    (parent : ι→V) : {W : Type u} → (C : Core b W) → (V ↪ W) →
      List ι → List ι → ℤ → Prop
  | nil {W} {C : Core b W} {e : V ↪ W} {done} :
      Realization G parent done C e → History hb G parent C e done [] C.physical
  | cons {W} {C : Core b W} {e : V ↪ W} {done} {i : ι} {is : List ι} {z : ℤ}
      (R : Realization G parent done C e) (hi : i∉done)
      (I : C.Insertion (e (parent i)) hb) :
      History hb G parent I.next (extendEmbedding e) (i::done) is z →
        History hb G parent C e done (i::is) z

namespace History
variable {V W : Type u} {ι : Type v} {b : ℕ} {hb : 0<b} {G : SimpleGraph V}
    {parent : ι→V} {C : Core b W} {e : V ↪ W} {done is : List ι} {z : ℤ}

/-- Forgetting labels yields the proved numerical model, preserving request IDs. -/
theorem numerical (H : History hb G parent C e done is z) :
    EulerState.History (b:ℤ) (fun i => C.rank (e (parent i))) C.physical is z := by
  induction H with
  | nil _ => exact .nil _
  | @cons W C e done i is z R hi I H ih =>
    refine EulerState.History.cons (x:=fun i => C.rank (e (parent i))) (i:=i) I.numerical_step ?_
    simpa only [extendEmbedding, Function.Embedding.coeFn_mk, Core.Insertion.next_old_rank] using ih

/-- Every chronological actual history has distinct request IDs. -/
theorem nodup_and_disjoint (H : History hb G parent C e done is z) :
    is.Nodup ∧ ∀ i∈is, i∉done := by
  induction H with
  | nil _ => simp
  | @cons W C e done i is z R hi I H ih =>
    constructor
    · apply List.nodup_cons.mpr
      refine ⟨?_, ih.1⟩
      intro hm
      exact ih.2 i hm (by simp)
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hi
      · intro hd
        exact ih.2 j hj (by simp [hd])

/-- The final graph is canonically identified with all completed requests. -/
theorem complete_graph (H : History hb G parent C e done is z)
    (hall : ∀ i, i∈done ∨ i∈is) :
    (Pendant.graph G parent (2*b)).IsTree ∧ Graceful (Pendant.graph G parent (2*b)) := by
  induction H with
  | nil R => exact R.complete (by simpa using hall)
  | @cons W C e done i is z R hi I H ih =>
    apply ih
    intro j
    have hj := hall j
    simp only [List.mem_cons] at hj ⊢
    tauto

/-- Completed histories expose the final actual labeling and exact changes to
all original labels, not just existence of an unrelated graceful order. -/
theorem complete_labeling (H : History hb G parent C e done is z)
    (hall : ∀ i, i∈done ∨ i∈is) :
    ∃ N, ∃ f : GracefulLabeling (Pendant.graph G parent (2*b)) N,
      N=C.edges+is.length*(2*b) ∧
      ∀ v, (f.label (.inl v)).val =
        if (C.labeling.label (e v)).val<C.cut then (C.labeling.label (e v)).val
        else (C.labeling.label (e v)).val+is.length*(2*b) := by
  induction H with
  | @nil W C e done R =>
    let J : C.graph ≃g Pendant.graph G parent (2*b) :=
      R.iso.trans (Pendant.completeIso G parent (2*b) done (by simpa using hall))
    let f := C.labeling.pullback J.symm
    refine ⟨C.edges,f,by simp,?_⟩
    intro v
    have hv : J (e v)=.inl v := by
      change Pendant.completeIso G parent (2*b) done _ (R.iso (e v)) = .inl v
      rw [R.original]
      rfl
    have hi : J.symm (.inl v)=e v := by rw [← hv]; exact J.symm_apply_apply _
    change (C.labeling.label (J.symm (.inl v))).val = _
    rw [hi]
    simp
  | @cons W C e done i is z R hi I H ih =>
    obtain ⟨N,f,hN,hf⟩ := ih (by
      intro j
      have hj := hall j
      simp only [List.mem_cons] at hj ⊢
      tauto)
    refine ⟨N,f,?_,?_⟩
    · change N= C.edges+(is.length+1)*(2*b)
      change N=2*b-1+C.edges+1+is.length*(2*b) at hN
      have hsize : 2*b-1+1=2*b := by omega
      nlinarith
    · intro v
      have hv := hf v
      change (f.label (.inl v)).val =
        if (I.next.labeling.label (.inr (e v))).val<I.next.cut then
          (I.next.labeling.label (.inr (e v))).val else
          (I.next.labeling.label (.inr (e v))).val+is.length*(2*b) at hv
      rw [I.next_old_label] at hv
      change (f.label (.inl v)).val =
        if shifted b C.cut (C.labeling.label (e v)).val<C.cut+b then _ else _ at hv
      simp only [shifted_low_iff] at hv
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      unfold shifted at hv
      split_ifs at hv ⊢ <;> omega

end History

/-- Lifting a numerical history needs no supplied graph-labeling provider. -/
theorem realize_numerical {V : Type u} {ι : Type v} {b : ℕ} (hb : 0<b)
    (G : SimpleGraph V) (parent : ι→V) (is : List ι) :
    ∀ {W : Type u} (C : Core b W) (e : V ↪ W) (done : List ι) (z : ℤ),
    Realization G parent done C e → is.Nodup → (∀ i∈is, i∉done) →
    EulerState.History (b:ℤ) (fun i => C.rank (e (parent i))) C.physical is z →
    History hb G parent C e done is z := by
  induction is with
  | nil =>
    intro W C e done z R hnd hdis H
    cases H
    exact .nil R
  | cons i is ih =>
    intro W C e done z R hnd hdis H
    cases H with
    | @cons l m z i is hs H =>
      obtain ⟨I, hI, _⟩ := C.insertion_of_step_with_endpoints (e (parent i)) hb hs
      refine .cons R (hdis i (by simp)) I ?_
      apply ih I.next (extendEmbedding e) (i::done) z
        (R.next i (hdis i (by simp)) I) (List.nodup_cons.mp hnd).2
      · intro j hj hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact (List.nodup_cons.mp hnd).1 hj
        · exact hdis j (by simp [hj]) hd
      · simpa only [extendEmbedding, Function.Embedding.coeFn_mk,
          Core.Insertion.next_old_rank, hI] using H


namespace Core
variable {V : Type u} {ι : Type v} {b : ℕ}

/-- Every starting core is identified with the empty request construction. -/
def initialRealization (C : Core b V) (parent : ι→V) :
    Realization C.graph parent [] C (Function.Embedding.refl V) where
  iso := Pendant.emptyIso C.graph parent (2*b)
  original _ := rfl

/-- A complete actual insertion history uses each request ID exactly once. -/
def CompleteHistory (C : Core b V) (hb : 0<b) (parent : ι→V) (is : List ι) (z : ℤ) : Prop :=
  History hb C.graph parent C (Function.Embedding.refl V) [] is z ∧ ∀ i, i∈is

/-- Fixed-order equivalence between actual graph insertions and the numerical
history. Request IDs, literal graceful orders, and original vertices survive. -/
theorem complete_iff_numerical (C : Core b V) (hb : 0<b) (parent : ι→V)
    (is : List ι) (z : ℤ) :
    C.CompleteHistory hb parent is z ↔
      EulerState.IsCompleteHistory (b:ℤ) (fun i => C.rank (parent i)) C.physical is z := by
  constructor
  · rintro ⟨H, hall⟩
    exact ⟨H.numerical, H.nodup_and_disjoint.1, hall⟩
  · rintro ⟨H, hnd, hall⟩
    exact ⟨realize_numerical hb C.graph parent is C (Function.Embedding.refl V) [] z
      (C.initialRealization parent) hnd (by simp) H, hall⟩

/-- The actual completed graph is the canonical graph of the original core,
one disjoint path per request ID, and precisely the requested parent attachments. -/
theorem complete_graph (C : Core b V) (hb : 0<b) (parent : ι→V)
    {is : List ι} {z : ℤ} (H : C.CompleteHistory hb parent is z) :
    (Pendant.graph C.graph parent (2*b)).IsTree ∧
      Graceful (Pendant.graph C.graph parent (2*b)) :=
  H.1.complete_graph (fun i => Or.inr (H.2 i))

/-- Theorem 3, for the specified successive interval-insertion procedure.
This is an equivalence with genuine edge-indexed Euler trails, not a criterion
for unrestricted graceful existence. It includes empty request sets and
arbitrary initial noncrossing-prefix parameter. -/
theorem exists_complete_history_iff_euler_trail (C : Core b V) (hb : 0<b)
    (parent : ι→V) :
    (∃ is z, C.CompleteHistory hb parent is z) ↔
      ∃ is k', (EulerState.requestGraph (b:ℤ) C.physical
        (fun i => C.rank (parent i))).IsEulerTrail 0 is k' := by
  have hn := EulerState.exists_complete_history_iff_euler_trail
    (show (0:ℤ)<b by omega) C.physical (fun i => C.rank (parent i))
  constructor
  · rintro ⟨is,z,H⟩
    exact hn.mp ⟨is,z,(C.complete_iff_numerical hb parent is z).mp H⟩
  · intro H
    obtain ⟨is,z,H⟩ := hn.mpr H
    exact ⟨is,z,(C.complete_iff_numerical hb parent is z).mpr H⟩

/-- Euler sufficiency delivers both an actual history and the specified graph. -/
theorem graph_of_euler_trail (C : Core b V) (hb : 0<b) (parent : ι→V)
    (he : ∃ is k', (EulerState.requestGraph (b:ℤ) C.physical
      (fun i => C.rank (parent i))).IsEulerTrail 0 is k') :
    (∃ is z, C.CompleteHistory hb parent is z) ∧
      (Pendant.graph C.graph parent (2*b)).IsTree ∧
      Graceful (Pendant.graph C.graph parent (2*b)) := by
  obtain ⟨is,z,H⟩ := (C.exists_complete_history_iff_euler_trail hb parent).mpr he
  exact ⟨⟨is,z,H⟩, C.complete_graph hb parent H⟩

/-- No requests gives the genuine empty history, with the original graph unchanged. -/
theorem empty_complete_history (C : Core b V) (hb : 0<b) [IsEmpty ι] (parent : ι→V) :
    C.CompleteHistory hb parent [] C.physical :=
  ⟨.nil (C.initialRealization parent), fun i => isEmptyElim i⟩

end Core

/-- An actual alpha-labeled tree is an initial core with prefix parameter zero. -/
def alphaCore {V : Type u} {G : SimpleGraph V} {n b : ℕ}
    (f : AlphaLabeling G n) (hG : G.IsTree) : Core b V where
  graph := G
  edges := n
  labeling := f.toGracefulLabeling
  tree := hG
  cut := f.cut
  cut_le := f.cut_le
  count := 0
  count_le := by simp
  noncross := by
    rintro ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hcross := f.cross (show G.Adj x y from he)
      simp only [edgeCrossesGap_mk]
      constructor
      · exact fun hn => (hn hcross).elim
      · rintro ⟨j,hj,hj',_⟩
        omega

/-- Positive even multiplicities at every original rank give actual complete
histories and graceful labeled trees, using the proved numerical Euler circuit. -/
theorem alpha_positive_even {V : Type u} {G : SimpleGraph V} {n b : ℕ}
    (f : AlphaLabeling G n) (hG : G.IsTree) (hb : 0<b)
    (count : Fin (n+1)→ℕ) (hpositive : ∀ p, 0<count p) (heven : ∀ p, Even (count p)) :
    let parent : (Σ p : Fin (n+1), Fin (count p)) → V := fun i => f.label.symm i.1
    let C : Core b V := alphaCore f hG
    (∃ is, C.CompleteHistory hb parent is C.physical) ∧
      (Pendant.graph G parent (2*b)).IsTree ∧ Graceful (Pendant.graph G parent (2*b)) := by
  dsimp only
  let C : Core b V := alphaCore f hG
  let parent : (Σ p : Fin (n+1), Fin (count p))→V := fun i => f.label.symm i.1
  obtain ⟨is,H⟩ := EulerState.alpha_positive_even_complete_history (by omega : 0<n+1)
    f.cut_le (show (0:ℤ)<b by omega) count hpositive heven
  have hr : (fun i => C.rank (parent i)) =
      (fun i : Σ p : Fin (n+1), Fin (count p) => EulerState.foldRank f.cut i.1) := by
    funext i
    change adjusted f.cut (f.label (f.label.symm i.1)).val = EulerState.foldRank f.cut i.1
    rw [Equiv.apply_symm_apply]
    rfl
  have hp : C.physical=(f.cut:ℤ)-2*(b:ℤ) := by simp [C,Core.physical,state,alphaCore]
  have H' : C.CompleteHistory hb parent is C.physical := by
    apply (C.complete_iff_numerical hb parent is C.physical).mpr
    simpa only [hr,hp] using H
  exact ⟨⟨is,H'⟩, C.complete_graph hb parent H'⟩

end ExactPath.EvenInsertion
