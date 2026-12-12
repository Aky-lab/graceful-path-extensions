import ExactPath.OrderedPatternLayoutSource
import ExactPath.DecoratedContractionPacket
import ExactPath.TreeBranchPatternQuotientLeaves

/-! Actual ordered-pattern data constructs a balanced alpha-labeling of the
count-only quotient used by decorated lifting. -/
namespace ExactPath.OrderedPattern
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace Data
variable {V : Type} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (D : Data G) (E : RootedEdgeEncoding G D.root)

 theorem minimum_child_root (c : {v : V // v≠D.root})
    (hmin : ∀e,D.rank (E.edge c)≤D.rank (E.edge e)) : E.parent c.val=D.root := by
  classical
  let F := OrderedBranchPacketData.ofRooted E (fun _=>1) (fun _=>Nat.zero_lt_one)
  cases h : F.parent c with
  | none => simpa [F,OrderedBranchPacketData.ofRooted] using h
  | some p =>
    have hp := D.source_parent_order E (fun _=>1) (fun _=>Nat.zero_lt_one) c p h
    have := hmin p
    omega

 theorem layout_balanced (c : {v : V // v≠D.root})
    (hmin : ∀e,D.rank (E.edge c)≤D.rank (E.edge e))
    (k : {v : V // v≠D.root} → ℕ) (hk : ∀e,2≤k e)
    (heven : ∀e,Even (k e))
    (hmargin : ∀e,(∑f∈D.earlier (E.edge e),k (E.edgeEquiv.symm f)/2)<k e/2) :
    ∃ n,∃ f : AlphaLabeling
      ((DecoratedContraction.layout E (fun _=>0) c (D.minimum_child_root E c hmin)).quotient k) n,
      2*f.cut=n+1 := by
  classical
  let w : G.edgeSet → ℕ := fun e=>k (E.edgeEquiv.symm e)/2
  have hwe (e) : w (E.edge e)=k e/2 := by
    change k (E.edgeEquiv.symm (E.edgeEquiv e))/2=k e/2
    simp
  have hw (e) : 0<w e := by
    have := hk (E.edgeEquiv.symm e)
    dsimp [w]
    omega
  have hke (e) : 2*(k e/2)=k e := by
    obtain ⟨a,ha⟩ := heven e
    omega
  let len := PacketContraction.quotientEdgeLengths c k
  have hpos := PacketContraction.quotientEdgeLengths_positive c k hk
  obtain ⟨_,n,f,hf⟩ := D.source_balanced E len hpos w hw (fun e=>by
    obtain ⟨a,rfl⟩ := E.edge_surjective e
    simpa only [hwe] using hmargin a) c hmin (by simp [len,PacketContraction.quotientEdgeLengths,hwe,hke])
    (by intro e he; simp [len,PacketContraction.quotientEdgeLengths,he,hwe,hke])
  let hc := D.minimum_child_root E c hmin
  let A := PacketContraction.rootedQuotientSubdivisionIso E (fun _=>1) (fun _=>Nat.zero_lt_one) c
    (show (OrderedBranchPacketData.ofRooted E (fun _=>1) (fun _=>Nat.zero_lt_one)).parent c=none by
      simp [OrderedBranchPacketData.ofRooted,hc]) k hk
  exact ⟨n,f.pullback A,hf⟩

/-- The central root branch is selected solely from the finite actual rank
order, before approximation counts or quotient labels are supplied. -/
theorem exists_layout_balanced [Nonempty {v : V // v≠D.root}] :
    ∃ c : {v : V // v≠D.root},∃ hc : E.parent c.val=D.root,
      ∀ (k : {v : V // v≠D.root} → ℕ), (∀e,2≤k e) → (∀e,Even (k e)) →
      (∀e,(∑f∈D.earlier (E.edge e),k (E.edgeEquiv.symm f)/2)<k e/2) →
      ∃ n,∃ f : AlphaLabeling
        ((DecoratedContraction.layout E (fun _=>0) c hc).quotient k) n,2*f.cut=n+1 := by
  classical
  obtain ⟨c,_,hc⟩ := Finset.exists_min_image Finset.univ (D.rank ∘ E.edge) Finset.univ_nonempty
  have hmin : ∀e,D.rank (E.edge c)≤D.rank (E.edge e) := fun e=>hc e (Finset.mem_univ e)
  exact ⟨c,D.minimum_child_root E c hmin,fun k hk heven hmargin=>
    D.layout_balanced E c hmin k hk heven hmargin⟩

end Data
end ExactPath.OrderedPattern
