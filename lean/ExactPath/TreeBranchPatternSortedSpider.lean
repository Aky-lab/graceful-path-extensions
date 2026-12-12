import ExactPath.TreeBranchPatternMatchedSpider
import ExactPath.SpiderFiveCanonical
import Mathlib.Data.Fin.Tuple.Sort

/-! # Sorting actual canonical spider arms without a labeling provider -/
namespace ExactPath.TreeBranchPattern

/-- Reindex only nondistinguished packets; the hub is fixed. -/
def canonicalPeripheralReindexIso {k : ℕ} (n : Fin (k+1) → ℕ)
    (hn : ∀ i,0<n i) (e : Equiv.Perm (Fin k)) :
    SpiderCanonical.graph (n ∘ packetIndexPerm e) (fun i => hn (packetIndexPerm e i)) ≃g
      SpiderCanonical.graph n hn :=
  packetReindexIso (SpiderCanonical.Vertex n) (SpiderCanonical.pieces n)
    (SpiderCanonical.roots n hn) (SpiderCanonical.ports n hn) e

@[simp] theorem canonicalPeripheralReindexIso_hub {k : ℕ} (n : Fin (k+1) → ℕ)
    (hn : ∀ i,0<n i) (e : Equiv.Perm (Fin k)) :
    canonicalPeripheralReindexIso n hn e
      (SpiderCanonical.hub (n ∘ packetIndexPerm e) (fun i=>hn (packetIndexPerm e i))) =
      SpiderCanonical.hub n hn := rfl

/-- Sorting is an explicit arm permutation, so no ordering assumption on the
original five-arm tuple remains. -/
theorem five_even_packets_graceful (u : Fin 5 → ℕ) (hu : ∀ i,2≤u i) :
    ∃ t, Nonempty (GracefulLabeling
      (SpiderCanonical.graph (fun i=>2*u i)
        (fun i=>by change 0<2*u i; have := hu i; omega)) t) := by
  let e := Tuple.sort (fun i : Fin 4 => u i.succ)
  let v := u ∘ packetIndexPerm e
  have hv : ∀ i,2≤v i := fun i=>hu _
  have hs := Tuple.monotone_sort (fun i : Fin 4 => u i.succ)
  have h23 : v 2≤v 3 := hs (show (1:Fin 4)≤2 by decide)
  have h34 : v 3≤v 4 := hs (show (2:Fin 4)≤3 by decide)
  obtain ⟨F⟩ := SpiderFive.canonical_graceful v hv h23 h34
  let E := canonicalPeripheralReindexIso (fun i=>2*u i)
    (fun i=>by change 0<2*u i; have := hu i; omega) e
  exact ⟨_,⟨F.pullback E.symm⟩⟩

/-- Every matched five-spider with long arms is actually graceful. -/
theorem matched_five_spider_graceful (n : Fin 5 → ℕ) (hmin : ∀ i,3≤n i)
    (P : ValleyPerfectPairing (starPathGraph n)) :
    ∃ t, Nonempty (GracefulLabeling (starPathGraph n) t) := by
  obtain ⟨u,hu,⟨E⟩⟩ := matched_spider_even_packets n hmin P
  obtain ⟨t,⟨F⟩⟩ := five_even_packets_graceful u hu
  exact ⟨t,⟨F.pullback E.symm⟩⟩

end ExactPath.TreeBranchPattern
