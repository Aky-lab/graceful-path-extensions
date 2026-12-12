import ExactPath.NestedDepthSearchGraph
import ExactPath.FiniteReportGraphCertificates
import Mathlib.SetTheory.Cardinal.Finite

/-! Completeness for literal named vectors, independently of any census.
The input is solely the executable `namedGood` predicate, not membership in a
candidate list or an assumption about the descending-length search. -/
namespace ExactPath.NestedDepth
open FiniteReport

set_option maxHeartbeats 0

/-- The vertex check contains the whole palette, including multiplicities. -/
theorem namedGood_vertex_perm {n es r} (hg : namedGood n es r = true) :
    r.Perm (List.range n) := by
  have hs : sort (· ≤ ·) r = List.range n := by
    have h := hg
    simp only [namedGood, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  exact (sort_perm (· ≤ ·) r).symm.trans (List.Perm.of_eq hs)

/-- The edge check likewise retains multiplicities of all edge lengths. -/
theorem namedGood_length_perm {n es r} (hg : namedGood n es r = true) :
    (es.map fun e => distance (r.getD e.1 n) (r.getD e.2 n)).Perm
      (List.range' 1 (n - 1)) := by
  have hs : sort (· ≤ ·) (es.map fun e => distance (r.getD e.1 n) (r.getD e.2 n)) =
      List.range' 1 (n - 1) := by
    have h := hg
    simp only [namedGood, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  exact (sort_perm (· ≤ ·) _).symm.trans (List.Perm.of_eq hs)

/-- A named vector passing the vertex check has exactly the advertised size. -/
theorem namedGood_vector_length {n es r} (hg : namedGood n es r = true) :
    r.length = n := by
  simpa only [List.length_range] using (namedGood_vertex_perm hg).length_eq

/-- Looking up a valid named position returns a legal rank. -/
theorem namedGood_getD_lt {n es r} (hg : namedGood n es r = true)
    {u : Nat} (hu : u < n) : r.getD u n < n := by
  have hul : u < r.length := by simpa only [namedGood_vector_length hg] using hu
  apply List.mem_range.mp
  apply (namedGood_vertex_perm hg).mem_iff.mp
  rw [← List.getElem_eq_getD n (h := hul)]
  exact List.getElem_mem hul

/-- Distinct named positions have distinct ranks. -/
theorem namedGood_getD_injective {n es r} (hg : namedGood n es r = true) :
    BoundedInjective n (fun u => r.getD u n) := by
  intro u v hu hv huv
  have hn : r.Nodup := (namedGood_vertex_perm hg).nodup_iff.mpr (List.nodup_range)
  exact (List.getD_inj
    (by simpa only [namedGood_vector_length hg] using hu)
    (by simpa only [namedGood_vector_length hg] using hv) hn).mp huv

/-- Reconstructing a vector by its positions does not change that vector. -/
theorem range_map_getD_of_length {n : Nat} {r : List Nat} (hl : r.length = n) :
    (List.range n).map (fun u => r.getD u n) = r := by
  apply List.ext_getElem (by simp only [List.length_map, List.length_range, hl])
  intro i hi hir
  simp only [List.getElem_map, List.getElem_range]
  exact (List.getElem_eq_getD n (h := hir)).symm

/-- Every required positive length has an actual named source edge. -/
theorem namedGood_hasLengths {n es r} (hg : namedGood n es r = true) :
    HasLengths (fun u => r.getD u n) (n - 1) es := by
  intro k hk hkn
  have hm : k ∈ List.range' 1 (n - 1) := by
    simp only [List.mem_range'_1]
    omega
  obtain ⟨e, he, hlen⟩ := List.mem_map.mp ((namedGood_length_perm hg).mem_iff.mpr hm)
  exact ⟨e, he, hlen⟩

/-- Generic literal-vector completeness; it assumes only the source endpoint
bounds and the independent Boolean labeling check. -/
theorem namedGood_mem_search {n es r} (he : InBounds n es)
    (hg : namedGood n es r = true) : r ∈ search n (n - 1) ⟨es, []⟩ := by
  have hr := range_map_getD_of_length (namedGood_vector_length hg)
  rw [← hr]
  exact search_complete (namedGood_getD_injective hg)
    (fun u hu => namedGood_getD_lt hg hu) (n - 1) ⟨es, []⟩
    (by intro p hp; cases hp) he (namedGood_hasLengths hg)

/-- The retained named orders are precisely the independent labeling check. -/
theorem mem_namedOrders_iff_namedGood {n es r} (he : InBounds n es) :
    r ∈ namedOrders n es ↔ namedGood n es r = true := by
  constructor
  · exact namedOrders_sound
  · intro hg
    exact List.mem_filter.mpr ⟨namedGood_mem_search he hg, hg⟩

/-- Any complete search inventory whose rows pass the independent checker is
exactly the type of valid named vectors. The inventory may remove duplicates. -/
theorem mem_census_iff_namedGood {n es} {census : List (List Nat)}
    (he : InBounds n es)
    (hcover : ∀ r, r ∈ search n (n - 1) ⟨es, []⟩ → r ∈ census)
    (hgood : census.all (namedGood n es) = true) {r : List Nat} :
    r ∈ census ↔ namedGood n es r = true := by
  constructor
  · intro hr
    exact List.all_eq_true.mp hgood r hr
  · intro hg
    exact hcover r (namedGood_mem_search he hg)

/-- Cardinality belongs to the independently specified subtype, not merely to
the length of an unchecked inventory. -/
theorem card_namedGood_of_census {n es} (census : List (List Nat))
    (hn : census.Nodup)
    (hmem : ∀ r, r ∈ census ↔ namedGood n es r = true) :
    Nat.card {r : List Nat // namedGood n es r = true} = census.length := by
  apply Nat.card_eq_of_equiv_fin
  exact (Equiv.subtypeEquivRight (fun r => (hmem r).symm)).trans
    (List.Nodup.getEquiv census hn).symm

/-- An actual graph-level graceful labeling also occurs in every complete
inventory, with its original named vertex identities unchanged. -/
theorem source_labeling_mem_census {n es} {census : List (List Nat)}
    (he : InBounds (n + 1) es)
    (hcover : ∀ r, r ∈ search (n + 1) n ⟨es, []⟩ → r ∈ census)
    (f : GracefulLabeling (sourceGraph (n + 1) es) n) :
    (List.range (n + 1)).map (sourceRanks f) ∈ census :=
  hcover _ (source_labeling_occurs he f)

/-- Independent checks on a complete inventory apply to every actual labeling;
no Boolean-checking assumption is imposed on that labeling. -/
theorem source_labeling_namedGood_of_census {n es} {census : List (List Nat)}
    (he : InBounds (n + 1) es)
    (hcover : ∀ r, r ∈ search (n + 1) n ⟨es, []⟩ → r ∈ census)
    (hgood : census.all (namedGood (n + 1) es) = true)
    (f : GracefulLabeling (sourceGraph (n + 1) es) n) :
    namedGood (n + 1) es ((List.range (n + 1)).map (sourceRanks f)) = true :=
  List.all_eq_true.mp hgood _ (source_labeling_mem_census he hcover f)

/-- Fixed graph endpoint bounds, checked without any candidate enumeration. -/
theorem nestedWitnessTree_inBounds : InBounds 12 nestedWitnessTree := by
  unfold InBounds nestedWitnessTree
  decide +kernel

/-- Every independently valid twelve-vertex named vector reaches the search. -/
theorem nested_namedGood_mem_search {r : List Nat}
    (hg : namedGood 12 nestedWitnessTree r = true) :
    r ∈ search 12 11 ⟨nestedWitnessTree, []⟩ :=
  namedGood_mem_search nestedWitnessTree_inBounds hg

/-- Consequently no independently valid named vector can be omitted by the
filtered search used in the census. -/
theorem nested_mem_namedOrders_iff {r : List Nat} :
    r ∈ namedOrders 12 nestedWitnessTree ↔ namedGood 12 nestedWitnessTree r = true :=
  mem_namedOrders_iff_namedGood nestedWitnessTree_inBounds

#print axioms card_namedGood_of_census
#print axioms source_labeling_namedGood_of_census
#print axioms nested_namedGood_mem_search
#print axioms nested_mem_namedOrders_iff

end ExactPath.NestedDepth
