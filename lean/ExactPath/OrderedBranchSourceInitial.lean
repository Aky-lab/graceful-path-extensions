import ExactPath.OrderedBranchSourceJoin

namespace ExactPath
namespace OrderedBranchPacketData

namespace SourceEmbedding

/-- The distinguished source edge, with its prescribed odd length, is the
initial one-edge packet. All source data is preserved by the embedding. -/
def centralWidth (F : OrderedBranchPacketData) (w : F.E → ℕ)
    (hw : ∀ e, 0<w e) (c : F.E) (hp : F.parent c=none)
    (hl : F.length c=2*w c-1) :
    SourceEmbedding (single (2*w c-1) (by have := hw c; omega)) F where
  edge :=
    { toFun := fun _ => c
      inj' := fun x y _ => @Subsingleton.elim (Fin 1) inferInstance x y }
  length_eq := fun _ => hl.symm
  parent_eq := fun _ => hp.symm

@[simp] theorem centralWidth_edge (F : OrderedBranchPacketData) (w : F.E → ℕ)
    (hw : ∀ e, 0<w e) (c : F.E) (hp : F.parent c=none)
    (hl : F.length c=2*w c-1) (e : Fin 1) :
    (centralWidth F w hw c hp hl).edge e=c := rfl

@[simp] theorem mem_range_centralWidth (F : OrderedBranchPacketData) (w : F.E → ℕ)
    (hw : ∀ e, 0<w e) (c : F.E) (hp : F.parent c=none)
    (hl : F.length c=2*w c-1) (e : F.E) :
    e ∈ Set.range (centralWidth F w hw c hp hl).edge ↔ e=c := by
  constructor
  · rintro ⟨x,hx⟩
    exact hx.symm
  · rintro rfl
    exact ⟨(0 : Fin 1),rfl⟩

@[simp] theorem mem_range_centralWidth_iff_mem (F : OrderedBranchPacketData)
    (w : F.E → ℕ) (hw : ∀ e, 0<w e) (c : F.E) (hp : F.parent c=none)
    (hl : F.length c=2*w c-1) (e : F.E) :
    e ∈ Set.range (centralWidth F w hw c hp hl).edge ↔ e ∈ [c] := by
  simpa only [List.mem_singleton] using mem_range_centralWidth F w hw c hp hl e

end SourceEmbedding

/-- The odd central edge has root index zero and distal deficit zero on the
independently defined simultaneous-subdivision graph. -/
theorem single_indexing (a : ℕ) (ha : 0<a) :
    ∃ f : AlphaIndexing (single (2*a-1) (by omega)).graph a a,
      classIndex (f.vertex none)=0 ∧
      classDeficit (f.vertex none)=a-1 ∧
      ∀ e : Fin 1, classDeficit
        (f.vertex ((single (2*a-1) (by omega)).tip (some e)))=0 := by
  have ht : AllowedPathEndpoint ((2*a-1)+1) 0 := by constructor <;> omega
  have h := exists_path_ports ((2*a-1)+1) 0 ht
  have hsize : ((2*a-1)+1+1)/2=a := by omega
  have hsize' : ((2*a-1)+1)/2=a := by omega
  rw [hsize,hsize'] at h
  obtain ⟨g,hin,hroot,hout⟩ := h
  let i := singleIso (2*a-1) (show 0<2*a-1 by omega)
  let f := orderedBranchIndexPullback i.symm g
  refine ⟨f, ?_, ?_, ?_⟩
  · exact hin
  · simpa [hsize] using hroot
  · intro e
    have he : i.symm ((single (2*a-1) (by omega)).tip (some e)) =
        pathLast ht.pos := by
      apply Fin.ext
      change (2*a-1-1)+1 = (2*a-1+1)-1
      omega
    have hv (x : (single (2*a-1) (by omega)).Vertex) :
        f.vertex x = g.vertex (i.symm x) := rfl
    rw [hv,he]
    exact hout

/-- Initialize the source induction. Its deficit bounds are actual source
nonancestor loads, not a supplied endpoint-labeling condition. -/
theorem sourceInitial_indexing (F : OrderedBranchPacketData) (w : F.E → ℕ)
    (hw : ∀ e, 0<w e) (c : F.E) (hp : F.parent c=none)
    (hl : F.length c=2*w c-1) :
    ∃ f : AlphaIndexing (single (2*w c-1) (by have := hw c; omega)).graph (w c) (w c),
      classIndex (f.vertex none)=0 ∧
      ∀ p : Option (Fin 1), classDeficit
        (f.vertex ((single (2*w c-1) (by have := hw c; omega)).tip p)) ≤
          F.nonancestorLoad w [c] (p.map (SourceEmbedding.centralWidth F w hw c hp hl).edge) := by
  obtain ⟨f,hin,hroot,hout⟩ := single_indexing (w c) (hw c)
  refine ⟨f,hin,?_⟩
  intro p
  cases p with
  | none =>
    change classDeficit (f.vertex none) ≤ F.nonancestorLoad w [c] none
    rw [hroot,nonancestorLoad_cons]
    simp [TipAncestor]
  | some e =>
    exact (hout e).trans_le (Nat.zero_le _)

end OrderedBranchPacketData
end ExactPath
