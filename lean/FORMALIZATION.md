# Exact path extension formalization

This development targets the manuscript and proof notes at main commit
`4710f30ce0f95e6a02902008d13da58c6f2f05e4`. It is in progress.
All five main theorem statements are now formalized on actual graphs. Further
research-note quantitative refinements and finite reports remain in progress;
this is not a whole-repository completion claim.

## Main graph statements and foundations

- `Basic`, `Transform`, `IndexLabeling`, `BandInversion`: actual finite-graph
  graceful and alpha labelings, isomorphism transport, complementation,
  class-index coordinates and reversal of both bands. Vertex ranks and edge
  differences are explicit bijections, retaining individual edge identities.
- `PathOrders`, `PathOrdersGraph`, `TwoPointPath*`: constructive path labelings
  for both parities, with prescribed endpoint conditions, singleton cases,
  explicit first/last ranks and two-point low/high placement. These are proved
  without importing a path-labeling existence axiom.
- `BlockJoin*`, `IntervalPalette`: actual bridge graphs, tree preservation,
  literal vertex/edge bijections, exact rank formulas and the full interval-order
  iff. Noncrossing differences must be exactly the initial positive multiples
  of the inserted block order; the unique missing bridge difference is derived.
  Exterior cuts and singleton inputs are included.
- `RootedTreeInduction`, `LeafTail*`, `RootedTailTheorem`: every finite tree at
  any specified root admits an alpha-labeled positive pendant tail. The proof
  constructs the leaf step using explicit path formulas and transports it to
  the original tree. Every sufficiently long pendant tail works, in both parities.
- `ConnectorGraph`, `EdgeSubdivisionGraph`, `OneEdgeSubdivision*`,
  `KotzigSubdivision`: a self-contained proof that replacing any chosen actual
  edge of any finite tree by a sufficiently long path yields an alpha labeling.
  `alpha_subdivideEdge_eventually` covers every sufficiently large internal-vertex
  count, without a parity or seed-provider hypothesis. Deleting the exact edge,
  extracting both actual components and reconstructing the identical target
  graph are part of the proof. The quantitative two-seed even-connector bound
  and the odd-prefix argument are explicit. This closes the notes' external
  one-edge theorem dependency; no global explicit threshold is claimed here.
  The reconstructed arguments are documented in
  [the pendant seed note](../proofs/proof_pendant_alpha_seed.txt) and
  [the connector note](../proofs/proof_long_alpha_connector.txt).
- `AlphaSearch`, `UniformTailSeed*`: an executable exhaustive alpha-labeling
  test and increasing seed search. `UniformTailSeed.c b` is a computable uniform
  bound on the total order of alpha seeds for all rooted trees of order at most
  `b`, with either positive stub parity. Termination is discharged by the proved
  graph theorem, not an input oracle. Runtime smoke checks include `c 0 = 0`
  and `c 1 = 3`. No efficiency bound for this exhaustive search is claimed.

## Theorem 1: six arbitrary fixed subdivision sites

`OrdinarySites.six_site_graceful_exceptions_finite` in `OrdinarySixSites`
proves that any actual finite tree has only finitely many nongraceful subdivision
vectors at any set of at most six original edge sites. The positive-length form
retains every unselected edge at length one. `six_site_positive_lengths_threshold`
gives one existential threshold on the total number of inserted vertices, with
the literal requested graph as its target. No length-ratio or parity hypothesis,
seed, quotient-labeling, induction or isomorphism provider remains. The analogous
five-site statements are also proved. No computable threshold is asserted.

The proof separates bounded-coordinate absorption, multiple-major-edge cases
using four-site alpha minors, and the delicate single-major-edge case. The latter
keeps an ordinary graceful five-site component distinct from the alpha-labeled
other component, then uses the quantitative prescribed-port connector. It does
not strengthen ordinary gracefulness into alpha gracefulness. The actual
single-connector graph bridge includes zero interior vertices and preserves
original identities.

## Theorem 2: arbitrary many exact connectors

`ExactPath.many_connector_theorem` in `ManyConnectorTheorem` proves
the actual target is a tree and graceful when the central and peripheral input
trees have at most `b` vertices and every connector length lies in
`[short, short+spread]`, with

```text
short >= 80*spread + 260*UniformTailSeed.c(b) + 120.
```

The constant is independent of the number of connectors. The public theorem
accepts arbitrary finite `SimpleGraph` trees, their prescribed attachment vertices
and literal lengths. Central attachment vertices may repeat. There is no initial
labeling, seed, ordering, boundary certificate or isomorphism premise. One
connector is included. The target has exactly `L-1` internal vertices on each
`L`-edge connector, with no padding or discarded vertices.

`StarSeedPreparation` and `StarPreparation` choose all stub parities and bounded
alpha seeds. `StarConnectorTransport*` constructs the graph identifications,
preserving original vertices and all requested lengths. `DistinguishedWidths`
controls every central port and the root class imbalance. The discrepancy/physical
block modules construct a permutation and identify its exact vacancy palette;
`SeedPacketPermutationExistence` builds every local port labeling and returns the
original named packet. `StarPreparedAssembly` discharges all numerical and graph
inputs with the displayed constants. The final `Nat.card` interface requires no
supplied enumeration of the input trees.

`manyConnectorBound` is computable through the finite seed search. The labeling
existence proof uses classical choices; no efficient construction or runtime
bound for Theorem 2 is asserted.

## Arbitrary-host four-leaf-pattern theorem

`FourLeafPatternTheorem` proves finite alpha-labeling exceptions for any finite
host tree whose quotient obtained by contracting all unselected edges has at most
four leaves. There is no bound on the number of selected edges in this statement.
The actual requested subdivision retains every old vertex and all prescribed
interior vertices. `positive_lengths_finite_exceptions` and
`positive_lengths_threshold` use positive replacement lengths, while the underlying
API counts inserted vertices. In particular,
`four_site_positive_lengths_threshold` covers four arbitrary selected edges.
The threshold is existential; no computable numerical bound is asserted.

The proof includes strong induction on the number of selected edges, actual
bounded-coordinate absorption and strict site reduction. `FourLeafPattern*`
chooses fixed alpha stubs for fixed minor components and supplies alpha seeds for
varying components using that induction. `DecoratedStub*` proves exact absorption
back to the original target, with old vertex identities preserved. This closes
the research note's global four-leaf-pattern result. It is distinct from the
manuscript's valley-spine Theorem 4, now proved separately below.

`GeneralPacketSparseCompound*` and `DecoratedSparse*` prove the actual graceful
and alpha sparse compound lifts. Seed alpha labelings determine their true vertex
orders; parity-dependent ordinary seeds, incoming tips, original exits and the
root's far-tail exit are constructed. Exact group sizes, corrected totals and the
stated reserve give labelings of the same independently defined decorated graph.
Here the connector parameter counts internal vertices, so its physical edge
length is one larger. These generic lifting interfaces still explicitly accept
seed labels and a quotient labeling; the four-leaf theorem supplies them internally.

`TreeBranchPatternSmallQuotientAssembly` constructs a graceful count-only quotient
for every nontrivial source tree with at most six edges, using the same even
approximating counts and preserving their weak order. Root and central edge are
chosen before those counts. This includes the degree-five, adjacent degree-three/
four, and six-star cases. It does not alone prove the arbitrary-host six-site
Theorem 1; `OrdinarySixSites` supplies that global assembly as described above.
`Multiscale*` proves actual seed-order and fixed-stub overhead estimates,
parity corrections, exact totals and a sufficient reserve.

`OrderedBranchRightTheorem` adds the finite source construction's optional
non-strict right-branch inequality outside the central branch. Ordered pattern
contraction/component ancestry and side inheritance are proved from actual
edge deletion, and `OrderedBranchApproximation` preserves the strict finite
inequalities with the same approximation witness. `ValleySubsequences` and
`ValleyLimits` prove valley preservation under subsequences, nonnegative scaling
and coordinate limits without assuming a common turning point. The first
`ValleyPattern*` modules construct actual spine coordinates and retained
junction/pendant contraction facts. The later ordered assembly described below
completes Theorem 5; the later valley assembly now completes Theorem 4.

## Theorem 3: actual equal-even-path insertion histories

`EvenInsertion*` defines literal sequences of graceful interval insertions,
original-vertex embeddings and a canonical graph of disjoint requested pendant
paths. Requests retain their individual IDs, including repeated parents.

`EvenInsertion.Core.exists_complete_history_iff_euler_trail` proves the full iff
between complete actual histories and the edge-indexed Euler trail in the stated
request graph. It includes the empty instance and arbitrary valid initial
noncrossing prefix. `History.complete_labeling` preserves old low ranks and shifts
old high ranks by exactly the number of inserted vertices. The final graph has
exactly the requested paths, with no lost or duplicated request.

`EulerLineCriterion*` proves the support/parity criterion itself, treating parallel
edges distinctly and loops with degree two. Consecutive occupied bins, prescribed
start incidence and the zero/two odd-degree alternatives give the graph-history
criterion. Positive even counts at every old rank construct the actual graceful
extension. The Euler proof constructs witnesses classically; it is not an exported
executable Euler-trail algorithm.

This necessity concerns the specified interval insertion procedure. It is not a
claim that a target lacking such a history has no other graceful labeling.

## Exact ancillary constructions

- `RegularGap*`: the suffix-set characterization, actual edge-difference
  projection, connected-cut uniqueness, adjacent-slot thresholds and preservation
  under insertion. Prescribed-tip path continuation is possible exactly in the
  stated unit-gap case, with arbitrary finite repetition.
- `PairArmCorollaries`, `PacketSizeRigidity*`: the unit-edge restriction and the
  size rigidity of successive literal packet insertions. The intermediate mixed
  palette is derived from the actual first insertion, not assumed. Both packets'
  nontriviality and the relevant bounded internal gap are explicit.
- `StarPairArm*`: the star-specific leaf reordering and full actual insertion
  history when at least one leaf multiplicity is even, allowing zero. The resulting
  graph retains the named leaves and individual requests. Exact vertex/edge counts
  and the unused-leaf and zero-request cases are included.
- `ClassIndexChain*`: actual path-piece chains, exact recurrence/partition tests,
  global boundary necessity, class swapping, and ordinary alpha/indexing
  equivalence. The universal path endpoint identity derives its own class
  balance/orientation. The monotone odd-arm family includes either, both or
  neither optional exterior path with the source's bounds. The separate R4
  three-tip obstruction is proved by the TipGap package described below; the
  remaining finite minimality claims are listed there separately.
- `QuantitativeConnector*`: the endpoint-offset lemma with exact bound
  `L >= 14 * max(max(|A|, b), 2) + 24`, where `A` is any supplied gracefully
  labeled core and `b` is the marked class size of the supplied alpha-labeled
  second component. The result labels the literal connector graph with `L` edges
  between its ports, independently of the second component's other class size.
  All original core ranks survive by translation or reflection; every original
  pairwise difference is preserved.

## Comparable subdivisions: complete bounded finite reduction

`ComparableContraction.finite_reduction_actual_edge_lengths` proves the full
finite-reduction note for any finite actual tree with at least two edges, an
actual chosen central edge, and positive lengths on its original edge set.
The central group size is its length plus one; every other group size is its
length. Write `S` for the maximum group size and suppose every group is at
least `S/R`, where `R >= 1`. The exact source constants are

```text
H0 = 2000*(m+1)^3
K0 = ceil(2*R)
Q  = m*(K0*H0^(m-1)+1)
B  = 1000000*(m+1)^2*Q^3.
```

If `S > B`, the theorem constructs positive group counts and an actual tree
quotient of order at most `Q`. Any graceful labeling of that fixed quotient
lifts to a graceful labeling of the literal prescribed subdivision. Counts,
quotient and endpoint choices are fixed before the quotient labeling is supplied.
Corrected path sizes may depend on that labeling, while preserving every group
size, individual old vertex, and requested adjacency. There is no caller-supplied
rooted encoding, geometry, ordering, incidence estimate, or graph-isomorphism
provider. This is a reduction, not a proof that every bounded quotient is graceful.

The dependency chain includes the exact bounded approximation window, integer
half-deficits, sparse same-group boundary flow, positive parity-preserving size
correction, actual weighted graph-incidence budget, root-to-port propagation,
local alpha endpoint realizers and the full vertex/edge palette. `PacketContraction*`
constructs the connected path fibers and original-vertex-preserving flattening
isomorphisms. `GeneralPacketComparableLift` discharges the actual corrected-path
lifting bound. The numerical approximation over real input is noncomputable;
no runtime guarantee is claimed. `ComparableContractionSmallest` proves the
conditional consequence that a globally smallest nongraceful target in this
bounded-ratio family has `S <= B`. It does not assert that such a tree exists.

`ComparableSixLeg.neighborhood_graceful` supplies the note's unconditional open
six-leg family. It kernel-verifies the explicit 16-vertex quotient and proves the
actual six-leg target graceful whenever its group sizes differ from
`(1,1,2,3,4,5)*X` by at most `X/1000000`, with `X >= 10000000`. Both the exact
graph and its treehood are proved; no graceful-quotient premise remains in this
corollary. This local family does not imply Theorem 1's unrestricted lengths.

## Exact unequal-path packet schemes

`PathPacketFeasibility*` proves an exact root-index test for a supplied nested
path-packet scheme, with actual endpoint state equations and arbitrary bijections
from quotient edges to vacant differences. `PathPacketBoundary*` proves the
complete affine-line feasibility test, eventual root-index zero/one criterion,
interior necessity, and the literal three-packet boundary example. The actual
lifting theorems retain the named quotient and individual prescribed path orders.
These are exact statements about the specified packet construction, not an iff
for unrestricted graceful labelings.

`PathPacketDecision` and `PathPacketEventualDecision` expose executable Boolean
finite and eventual tests from concrete scheme data, with kernel proofs of
correctness. `PathPacketNamedLayouts` quantifies over every pair-depth permutation,
band choice, endpoint choice and vacancy assignment for the same fixed named
quotient and packet orders. Its finite-family eventual all-or-none theorem closes
the mathematical coverage of all such layouts.

`PathPacketAllLayoutsDecision` and `PathPacketIndexedLayouts` now implement that
finite enumeration, including every root, pair-depth permutation, band, endpoint
choice and vacancy assignment, with proved finite and eventual answers and
stabilization. The indexed-tree wrapper constructs its own parent encoding.
`PathPacketPrescribed*` filters by the caller's fixed endpoint on each original
named incidence; choosing a different root does not free those constraints.
`PathPacketSignedOffsets` handles eventual orders `2*n+d(v)` for arbitrary fixed
integer offsets. Its intentionally anchored `decideAt` is only a tail test. The
separate `SignedOffsets.decidePhysicalAt` in `PathPacketSignedFinite` covers every finite input,
including valid orders before that anchor, and rejects orders below two. These
remain exact decisions for the prescribed nested scheme, not for unrestricted
graph gracefulness. No complexity bound is asserted for these enumerators.

## Canonical small-leaf quotients and structural transport

The `SmallLeaf*` and `SixArm*` modules prove the complete six-arm short/long split
with its supplied sorted half-counts, the balanced three/four-arm constructions,
the ordinary five-arm construction, all four matching-compatible double-junction
parity cases, and the stated degree-three/four canonical family. These are genuine
graph labelings, with the explicit parity and length hypotheses of their statements.

`TreeBranchPattern*`, `PacketContractionMatching`, and
`PacketContractionLeafDistance` derive the classification, matching, long-arm and
parity facts for an actual packet quotient with at most four leaves. The exported
`PacketContraction.treeQuotient_small_leaf_balanced_alpha` takes an original finite
tree with at most four leaves, any chosen original central edge, and even group
counts at least six. It constructs a balanced alpha labeling of the actual
count-only quotient, deriving its treehood and exact leaf correspondence rather
than assuming them. This individual interface is a finite quotient theorem. The arbitrary-host
four-leaf-pattern finite-exception theorem is proved separately in
`FourLeafPatternTheorem`, as described above.

`ComponentQuotient*` and `ComponentSubdivision*` extract actual deleted-edge
components, original edge identities, seed trees and the exact decorated graph
reassembly. `DecoratedContraction*` provides graph isomorphisms for mixed component
and ordinary-path pieces, including root far-tip connections and old-vertex
preservation. This structural packet alone does not identify its supplied width
parameter with actual seed order or establish the final labeling/margin interface.
`PacketContractionEncoding` constructs the ranked piece encoding from its explicit
structural rank and unique-root hypotheses.

`QuotientPacket*`, `GeneralPacket*`, and `QuotientAlpha*` supply actual uniform
path and named compound lifts, including the exact unequal-path bound
`8*n*(2*n+1)*D+16` and the midpoint alpha consequence. Seed labelings and rooted
incidence remain explicit inputs. These uniform compound wrappers use old seed
vertices as exits; the separate decorated graph bridge does not by itself supply
the complete root-far-tip labeling assembly. The later `DecoratedSparse*`
interfaces described above supply that assembly with actual seed cardinalities.

`OrderedBranchSourceTheorem.source_balanced_alpha` constructs the literal finite
source subdivision from the strict earlier-nonancestor width inequalities and the
supplied parent-before-child side orders. Its actual-tree wrapper extracts the
rooted encoding and target transport. `OrderedBranchRightTheorem` now supplies the optional non-strict
right-root-branch refinement outside the central branch. The global
`OrderedAsymptoticTheorem` now supplies Theorem 5 as described below.

`InternalEdgeInsertion*` proves the four-packet insertion on an actual chosen
edge, with the explicit endpoint-offset bounds, exact old-rank translation laws
and literal edge-subdivision target.

## Theorem 5: ordered-pattern finite alpha exceptions

`OrderedPattern.orderedExceptions_finite` in `OrderedAsymptoticTheorem`
proves finite alpha exceptions for arbitrary finite hosts and arbitrary fixed
numbers of designated sites. Its inputs are the actual quotient tree's fixed
root, branch sides, parent-before-child side orders, and a fixed positive relative
margin. `ordered_positive_exceptions_finite` and
`ordered_positive_length_threshold` use literal positive physical replacement
lengths and the exact original target. Bounded absorption, minor inheritance,
quotient construction, seed existence, graph transport and strong induction are
all supplied internally. The threshold is existential, not an executable bound.

`OrderedPatternFiniteChoices` compresses the rank order into finite codes while
preserving every earlier set. Its `length_dependent_positive_exceptions_finite`
and `length_dependent_positive_length_threshold` therefore allow the root, sides
and orders to depend on the length vector, while the positive margin stays fixed.
These are mathematical finite-union statements. The decision and operational
packages below supply executable existence tests and polynomial primitive-trace
bounds in their explicit arithmetic model, but not an executable schedule.

## Theorem 4: guarded valley-spine finite alpha exceptions

`ValleyPattern.valleyExceptions_finite` in `ValleyPatternTheorem` proves finite
alpha exceptions for an arbitrary finite host with an actual designated-edge
quotient admitting a leaf-to-leaf subcubic spine and single pendant side arms.
The side lengths form a valley in their actual canonical attachment order, and
each incident spine edge is at least its side arm. `ValleyPatternPhysicalLengths`
exposes these predicates directly on the positive physical replacement lengths:
`physical_lengths_threshold` gives one existential threshold on total inserted
vertices, with `ComponentSubdivision.full G L` as the literal target and every
unselected edge retained at length one. No computable threshold is asserted.

The proof supplies bounded-coordinate absorption, guard-preserving contraction,
actual minor pattern inheritance, the exact flat/nested trunk isomorphism,
same-count even approximation and midpoint quotient labels. Normalized limits
use total length; fixed-coordinate valley closedness requires no supplied common
turning point. Both varying minor seeds and fixed stubs are constructed through
strict-site induction and the proved one-edge foundation. Sparse correction,
all original vertex identities and exact target lengths survive the final graph
assembly. No seed, quotient-labeling, isomorphism or induction provider remains
in the public theorem.

## Executable target-only scheduling tests

`OrderedSchedulingIndexedTarget` supplies `indexedMarginCheck` and
`indexedPacketCheck` from a bare finite indexed tree with decidable adjacency,
positive rational lengths/positive natural widths and the stated margin input.
The graph itself supplies finite reachability, unique incoming parents, a
rooted encoding and all required ancestry. The Boolean iff theorems characterize
existence of actual root/branch-side/ancestor-first-order `Data`, rather than a
supplied schedule or encoding. The generic rational deadline criterion and the
strict integer variant are both covered. At most eight branch assignments per
root suffice for subcubic inputs; this is a proved candidate-count bound.

These algorithms decide existence. The schedule witness in their mathematical
correctness theorem uses classical choice; no computed schedule is exposed.

`OrderedSchedulingOperational*` supplies a separate, fully traced first-order
program from given adjacency and rational-length matrices for actual subcubic
trees. The program constructs its vertex lists, all eight side masks, deleted-edge
reachability, parent and ancestry arrays, deadlines, branch indices and numeric
checks. Derived table entries are explicitly written; no graph encoding, root
choice, side assignment or order is an executable input provider. The public
`Operational.evaluate_correct_and_cost` proves the same program's Boolean result
is equivalent to existence of actual relative-margin `Data`, and bounds its
primitive trace by

```text
30*n^6 + 10*n^5 + 16*n^4 + 152*n^3 + 154*n^2 + 67*n + 47.
```

`packetEvaluate_correct_and_cost` adds a charged maximum scan for natural widths
represented as rationals and gives the strict-integer criterion, with bound
`30*n^6 + 10*n^5 + 16*n^4 + 152*n^3 + 161*n^2 + 76*n + 53`.
These are promised-input theorems: treehood, subcubic degree, matrix fidelity and
positive edge lengths are hypotheses, not a separately costed validation phase.
The explicit model charges unit rational/natural arithmetic and abstract array
operations, including allocation; proof terms, fixed-arity packaging and the ghost
trace's own storage/concatenation are not charged. No bit-complexity, Lean/GMP,
compiler-erasure, physical-memory or hardware-timing guarantee is asserted.
Six earlier cost-related modules are imported only for semantic proof identities;
the new evaluator does not execute their reserved-cost routines.

## Kernel-certified two-slot obstruction

`TipGapTheorem` proves the ten-vertex obstruction for every actual initial
graceful labeling and all sequential or adjacent insertion slots. The finite
certificates use kernel reduction, not native decision. The counts 1,152, 384 and
144 have graph-level soundness, completeness and no-duplicate proofs; 384 counts
first-insertion records, not distinct predecessor orders. Separated success is
characterized by the actual insertion equations.

The same package proves the marked three-leg alpha obstruction (R4) for arbitrary
positive leg lengths and both class orientations. `TipGapRooted*` now supplies a kernel-certified catalogue of all 486 rooted tree
types through nine vertices, with root-preserving graph-isomorphism coverage from
all 1,446 one-leaf attachments. Every type has an actual sequential-or-adjacent
history. Together with the ten-vertex obstruction this proves union minimum ten.
`TipGapSix*` independently proves the sequential minimum six, all twelve initial
graceful orders, sixteen first-insertion records, and no sequential completion.
The counts refer to literal graph labelings/records, not hash matches.

`TipGapNine*` proves the separate nine-vertex example for the actual named tree
with edges `01,02,03,04,15,16,57,68` and prescribed parent 8. Its exact counts
are 360 initial graceful orders, 36 admitting separated simultaneous insertion,
12 admitting a sequential insertion through a graceful intermediate, and zero
admitting adjacent final new ranks. These count named predecessor orders, not
extensions or graph-isomorphism classes. The new graph is literally the old tree
plus the path `parent–new1–new2`. This example is not an obstruction to the union
of sequential and adjacent rules, since twelve sequential orders succeed.

`TipGapLeafFamily*` proves the actual separated-success family for every positive
parameter. `TipGapSeparation*` bounds the number of prescribed vertices admitting
a simultaneous two-slot insertion by `4*K^2` for one fixed graceful predecessor,
with `K` at most its edge count and both slot orientations included.
`TipGapNoteExamples*` proves the exact four threshold rows and their complete
first-record orbit coverage, the seven-vertex simultaneous witness, persistence
of irregular gaps through actual finite histories, and adjacent-gap necessity.
`TipGapTwoVertexPruning*` proves that every finite tree of order at least three has
a two-vertex pruning of the stated sibling or leaf-parent form which leaves a
tree, including the singleton survivor. It does not assert graceful reinsertion.

## Close-length and comparable-extension corollaries

`ManyConnectorRatio.many_connector_ratio` specializes the stronger quantitative
connector theorem to the historical ratio `201/200`, uniformly in the number of
components. The sufficient shortest length is `2*manyConnectorBound b`; `b` bounds
the fixed core and all catalogue members. `ManyPendantRatio` specializes every
peripheral component to a distinct singleton tip, giving actual pendant arms with
exact vertex counts and unrestricted repeated old ports or parities.

`PendantSite*` constructs the actual augmented host and its distinct named edges,
then applies the proved four-site theorem. Its public graph omits zero-length
arms and retains exactly the sum of all prescribed pendant lengths as new vertices.
There are only finitely many non-alpha vectors for up to four arbitrary pendant
paths, hence in particular the note's three paths. Original adjacency is retained.
`PendantInternalSite` and `PendantSiteFiniteExceptions` also cover one actual
internal edge together with up to three pendant paths, including every zero face;
the note's mixed one-edge/one-pendant conclusion is explicit.

`ComparableSiteCorollaries` proves finite exceptions and a total-count threshold
for two actual original edges with arbitrary nonnegative counts. This is stronger
than the historical absolute-difference sufficient condition, which is exported
separately. No bounded-difference or parity regime is omitted.

`ClosePendantPreparation` supplies the actual first-path preparation with no upper
bound on that path: every old vertex has an inward offset in the stated fixed
window, independently of the first path's final length. The seven subsequent
`ClosePendant*` modules complete the actual simultaneous packing and graph
attachment: `unbounded_first_path` has no upper bound on its first arm,
`unbounded_first_ratio_201_200` retains the exact ratio for the remaining arms,
and `spider_explicit_bound` proves the sharp displayed sufficient bound
`88*spread+26`. Arbitrarily many arms, all parities and repeated old parents are
allowed. The literal named core and every new path vertex/edge are retained.

## Restricted all-crossing joins

`RestrictedJoin*` formalizes recursive joins from arbitrary alpha-tree bases,
allowing every literal all-crossing outer piece, all bridge choices, reflection
and graph isomorphism. `RestrictedStar.graceful_but_not_constructible` proves the
stated `S_k` family for every `k >= 4` is an actual graceful tree but cannot be
built by this entire recursive class, not merely by a bounded search or one
specified decomposition. Stronger direct-leaf variants are included. This is not
a claim excluding arbitrary interval joins with noncrossing edges.

## Regression-domain graph coverage

`RegressionEulerInputs` identifies all 3,120 input tuples of the Euler regression
and proves the actual history criterion for every one, including the exact
Walecki initial path order. `RegressionSixArmInputs` identifies all 10,707 sorted
short-cone vectors, constructs actual canonical six-arm graph labelings and
retains the hub-zero conclusion. These are kernel theorems about the scripts'
mathematical domains and target graphs, not proofs of Python execution, its search
implementation or random-number generator.

## Further checked ingredients and interfaces

- `Discrepancy*`: from finite piece identities and bounded widths/class errors,
  construct the extreme pairing, greedy order and pair orientations. Literal
  forward and reverse physical blocks have the `3*Delta`, `2*Delta`, `3*c`
  bounds and vacancy error at most `ceil(13*Delta + 3*c + 1)`, independently
  of the number of pieces.
- `AlphaOffsets`, `EvenTailOffsets`, `TwoWingOffsets`, `PrescribedPort`,
  `DistinguishedPiece`: exact old-vertex offset laws, realization of a specified
  port margin in either band and from either end, and the actual distinguished
  two-seed connector. Its central ports occupy the required common window and
  their band sides are independent of the long path parameters.
- `NestedPacket*`: actual star assembly retaining every component and bridge,
  nested vertex-rank bijections, exact internal color intervals and a complete
  palette bijection. The generic graceful-packing theorem requires explicit
  bridge-port distance equations and a bridge-to-vacancy permutation. Those are
  its geometric inputs, not a proof of the full many-connector theorem.
- `SubdivisionSubsequence*`: strict extraction from infinitely many bad natural
  vectors, stabilization of finite decorations, constant/divergent coordinate
  alternatives, compact normalized limits, a nonempty positive-limit set and
  a quantified minor-sum `o(total)` estimate. These are numerical results; the
  finite-exception reduction still explicitly requires the graph-level rule-out.
- `SimultaneousApproximation`: arbitrarily large common natural scales and
  even natural approximants above any fixed lower bound, with strict prescribed
  absolute error. Equal coordinates remain equal; rational vectors are covered.
  Finite strict-margin constraints can be enforced simultaneously. The proof uses
  compactness and is noncomputable. The separate `BoundedApproximation*` and
  `ComparableParameters` route supplies the exact bounded-ratio window and
  `B,Q` constants used in the completed finite reduction above.
- `Valley*`: robust real and integer transfer intervals, finite forbidden-midpoint
  avoidance and actual explicit trunk alpha labelings with both exterior paths.
  Uniformly bounded-error integer data need not remain a valley. The final
  `real_valley_eventual_balanced_quotient` supplies midpoint balance from a
  constructed perfect matching, for the stated even side/trunk/left-exterior and
  odd right-exterior pattern. Numerical guards remain explicit in this local
  result. The actual host-to-trunk identification and multiscale proof of
  Theorem 4 are supplied by the separate completed valley assembly above.
- `CompoundOffsets`: actual `2t`-vertex pendant extensions with exact entry
  margin and every original port's margin within the seed-order bound. The root
  quarter-width construction is also proved. This supplies a local compound
  ingredient, not the full global lifting theorem.
- `DeadlineScheduling`: the finite-poset cumulative effective-deadline iff and
  relative-margin/strict-integer equivalents. The schedule is a noncomputable
  mathematical construction using real deadlines. The new indexed decision
  functions above supply the target-only finite search. The distinct operational
  package supplies the fully traced arithmetic-model bound described above.

The main theorem program is supplied by the five graph-level endpoints above.
Remaining work includes extending the certified order-ten interval-join prefix
through order fourteen, graph-isomorphism catalogue endpoints, the full
inherited-deletion histogram, and coverage of the other finite numerical reports.
The all-layout algorithms decide their specified packet construction, not
unrestricted graceful existence. Some active packages are
locally checked but intentionally excluded until independent review and publication.
A passing Python experiment is not a general proof or a kernel certificate.

## Recursive interval orders and inherited deletion histories

`IntervalExperimentReflection` proves normalization idempotence, reflection
invariance and uniqueness of the canonical representative among literal reachable
states. `IntervalExperimentFast*` proves the optimized bitmap, index, witness and
closure checker sound and complete for the specified recursive interval-join
procedure. Its finite prefix has exact normalized rank-order counts
`1,1,1,2,6,19,65,225,810,2911` at vertex orders one through ten.
The separately staged order-ten provider imports no order-eleven-to-fourteen
data; its witness, index, uniqueness and exhaustive closure checks are ordinary
Lean sources, requiring no generated build step or precompiled proof object. These are neither
unrooted tree-isomorphism counts nor counts of all graceful labelings. The generic
rank bound of sixteen does not certify any further numerical endpoint without
its corresponding literal witness and exhaustive closure proofs. Serializers and
hash/index metadata supply checked data, never assumed collision-free oracles.

`NestedDepthHistory*` formalizes actual leaf deletion, the induced old graph and
increasing compression of every retained rank. Its maximum theorem covers every
legal inherited-order history from a given bounded, duplicate-free inventory
of at most 34 edges. The explicit
named twelve-vertex tree has a graceful starting order with exact maximum depth
seven, and the displayed chain is identified with that same graph and labeling.
This does not yet certify the exhaustive 3,640-order histogram.

`RegressionExtremeTipInputs` identifies the 54 ordered triples in the small
extreme-tip report and proves the 16 positive / 38 negative classification for
its stated alpha-endpoint condition. These are ordered inputs, not graph types.
`FiniteReportSourceSoundness` supplies a generic checked isomorphism from an
independently specified input graph to a ranked output fixture, with actual
source treehood and graceful/alpha pullbacks. Its rank map uses the explicit
finite decoding convention; raw vector equality needs the accompanying literal
bounds. The full generated applications and remaining numerical reports are
separate from this generic bridge.

## Source reproducibility and verification

The older close-length batch check imported an absent helper module. It now uses
its equivalent alpha-validation, extension and band-reversal functions from the
existing `verify_decorated_close_connectors.py`. The separately cited
`consecutive_tip_gap_audit.py` is absent; the narrower six-vertex sequential
minimality report is now independently kernel-certified by `TipGapSix*`. The
available through-nine rooted script tests the union of sequential and adjacent
insertion, which is independently certified by `TipGapRooted*`.

From this directory, with Lean 4.30.0:

```sh
lake exe cache get
LEAN_NUM_THREADS=1 lake build
lake env lean Audit.lean
```

Mathlib and every transitive dependency are pinned in `lake-manifest.json`.
`ExactPathAll` imports every checked module in the published snapshot, excluding
active work in progress. `Audit.lean` rejects dependencies outside `propext`,
`Classical.choice` and `Quot.sound`, including proof holes and native-decision
oracles. CI keeps the separate upstream mathlib cache enabled but disables the
whole-`.lake` GitHub cache after its extraction exhausted the runner disk. It builds
project objects fresh, then runs the same aggregate audit and all fourteen manuscript
Python regression entrypoints. Disk usage is logged before Lean and at job end;
this does not guarantee that a cold build fits every runner image. No theorem about
Lean runtime or bit complexity is asserted by this checkpoint.
