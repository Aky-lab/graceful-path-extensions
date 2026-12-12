import ExactPath.PathOrdersGraph
import ExactPath.DiscrepancyPortPacking

namespace ExactPath.ClosePendant
open NestedPacket

/-- Both ends of the endpoint's larger band are available in the conservative
quarter-order range, with either physical side prescribed. -/
theorem exists_path_endpoint (k v : ℕ) (side outer : Bool)
    (hv : v<(k/2+1)/2) :
    ∃ hk : 0<k, ∃ F : AlphaIndexing (SimpleGraph.pathGraph k)
      (if side then (k+1)/2 else k/2) (if side then k/2 else (k+1)/2),
      (F.vertex (pathFirst hk)).isLeft=side ∧
      indexedClassSize (F.vertex (pathFirst hk))=(k+1)/2 ∧
      classIndex (F.vertex (pathFirst hk))=
        if outer then v else (k+1)/2-1-v := by
  let e := if outer then v else (k+1)/2-1-v
  have he : AllowedPathEndpoint k e := by
    unfold AllowedPathEndpoint
    dsimp [e]
    cases outer <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega
  obtain ⟨F,hfirst,hlast,hs,hl⟩ := exists_alpha_indexing_path k e he
  have hw : indexedClassSize (F.vertex (pathFirst he.pos))=(k+1)/2 := by
    cases hh : F.vertex (pathFirst he.pos) with
    | inl j => rfl
    | inr j => simp [hh] at hs
  cases side with
  | true => exact ⟨he.pos,F,hs,hw,hfirst⟩
  | false =>
    refine ⟨he.pos,F.swapClasses,?_,?_,?_⟩
    · exact (swapClasses_color F _).trans (by rw [hs]; rfl)
    · change indexedClassSize ((F.vertex (pathFirst he.pos)).swap)=(k+1)/2
      cases hh : F.vertex (pathFirst he.pos) with
      | inl j => rfl
      | inr j => simp [hh] at hs
    · exact (swapClasses_index F _).trans hfirst
end ExactPath.ClosePendant
