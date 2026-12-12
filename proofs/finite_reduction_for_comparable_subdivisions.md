# Finite reduction for subdivisions with bounded length ratio

Fix a tree H with m>=2 edges, a central edge e, and R>=1. Replace edge i by a path of L_i edges. Put S_e=L_e+1 and S_i=L_i otherwise. Write S=max S_i and assume S_i>=S/R for all i. There are explicit constants B(m,R), Q(m,R) with the following property:

**If S>B, this exact tree has a connected-path contraction to a tree on at most Q vertices such that any graceful order of the contraction gives a graceful order of the original tree.** No extra vertices, restrictions on degrees of H, or leaves for filling missing ranks are needed. The contraction is selected before its labeling. The sizes of its path pieces are selected after its labeling, without changing its abstract shape or attachment endpoints.

Consequently verifying gracefulness of all the smaller contractions and the bounded-size targets suffices for the whole fixed-skeleton, bounded-ratio family. Any globally smallest counterexample of this form has S<=B. We do not establish gracefulness of all the finite contractions or a bound uniform in the skeleton and the ratio.

## Flexible subdivision of each path into pieces

Assign the whole central path to one group, and orient each other path outwards from the central pair, assigning it all its vertices except its parent endpoint. These m groups are disjoint paths of sizes S_i. Split group i into k_i consecutive nonempty pieces. Contract each piece to a vertex. The resulting tree G, its q=sum k_i vertices, and the endpoints used by its links depend only on the k_i and the skeleton, provided pieces have at least two vertices. Every link uses a piece endpoint. The maximum degree of G is at most 2m, since a piece can meet at most two original branching vertices, and its only other links continue its path.

Fix a graceful order g of G. Use the complementary path blocks from proof_unequal_path_packet_lift.txt. Here are the needed facts. The two rank blocks of piece v have indices 2g(v) and 2q-1-2g(v). Give the path alternating bits, with equal bits at joined endpoints; this is possible by tree traversal. Block widths are its two bit-class sizes, differing by at most one. Their placement depends on the parity of each piece size and on the chosen bits. The depth of v is its smaller block index, and the depths run through 0,...,q-1. In increasing numerical order the first q blocks follow increasing depth; the next q follow decreasing depth.

Write E_i for the start of block i and P_d for the sum of the sizes of the d innermost pieces. A path with an alpha labeling in its two blocks supplies a consecutive interval of internal lengths; the length increases by the size of the gap between the blocks. These nested intervals leave precisely P_1,...,P_(q-1) vacant. Use P_d on the unique link whose quotient labels differ by d. Its two block indices i,j have the same parity and |j-i|=2d. If the parent endpoint has within-block index t, the forced child index is

    t' = t + E_i-E_j + sign(j-i) P_d.

On any path, a prescribed endpoint index away from the middle is possible, by [Cattell's path endpoint theorem, as stated in Shan and Zhong, Lemma 2(c)](https://arxiv.org/html/2605.14295v2). For even order the endpoints have equal indices in opposite bands. For odd order they are in the larger band with indices summing to its width minus one. These identities follow by summing the high-minus-low differences along the path. In particular min(t,w-1-t), the margin in a band of width w, is equal for the two ports of a piece. One prescribed entry determines the other, so tree traversal suffices.

## Moving the size corrections to a few boundaries

For fixed k_i, let f_i be S_i mod 2 and choose one piece in each odd group to have odd size. Put W=floor((sum S_i-sum f_i)/(2q)). Initially use 2W vertices per piece plus the required parity bits. Add two vertices to each of enough distinct pieces to make the global total exact; fewer than q such additions are needed. The initial band widths lie in [W,W+2]. The group errors are even; let D_i be half its desired total minus half its initial total, and set D=sum |D_i|. Their sum is zero.

Record the group names in depth order. Consecutive names give a connected graph on the m names. Select a spanning tree of that graph and one witnessing boundary for each of its edges. Route the demands D_i along that tree, using at most D units across each selected boundary (the net demand on one side). Transfer that many units from one piece to its neighbor at the boundary, where a unit means one vertex in **each** of the piece's two blocks. The group totals are now exact, the total number of pieces is unchanged, and all parities are unchanged.

Write b_v for the change to each of v's widths. At most 2(m-1) pieces change and |b_v|<=2D. A cumulative sum in depth order changes only at the selected boundaries, by at most D there, since a transfer contributes to exactly one proper prefix. Hence at most 2(m-1) starts E_i change, each by at most D. At most m-1 of the P_d change, each by at most 2D.

We claim the following sufficient inequality:

    W >= 100(q+1)^2 + 200(m+1)^2 D.                         (1)

In the initial widths each bridge changes the within-block index by at most 4q, since both P_d and the intervening block width sum consist of 2d widths in [W,W+2]. The two endpoint widths differ by at most 2. The margin change on a bridge is bounded by the absolute index change plus the absolute width change; this holds even for proposed indices outside a block. Summing the extra costs caused by the transfers on any route in G, the E_i terms cost at most 2(m-1)(2m)D, since each exceptional block has at most 2m incident links. The P_d terms cost at most 2(m-1)D because each link length d is used just once in G. The b_v terms in the width changes cost at most 2(m-1)(2m)(2D). The total margin drift is therefore bounded by 6q^2+16(m+1)^2D. The calculation remains valid when physical block orientations alternate, because it bounds absolute costs.

Start the root port at index floor(W/4). Its margin equals this index since every final width is at least W-2D. Under (1), every propagated margin is positive and strictly less than half its width minus one, by the drift bound. Thus indices are in range and avoid the exceptional midpoint for odd paths. Choosing path orders successively realizes every required bridge and fills the exact difference interval. This proves the lifting claim.

## An unconditional six-leg example

Take H to be a star of degree six and choose the group piece counts (1,1,2,3,4,5), with the first leg central. Number pieces consecutively starting at zero, in group order and outwards on the last five legs. A graceful contraction order is (13,2,5,6,3,12,9,1,14,0,15,8,10,4,11,7). In particular every six-leg target with |S_i-k_i X|<=X/10^6 for X>=10^7 is graceful. Indeed the mean-size calculation below gives D<=6X/10^6+48 and W>=0.49X, which imply (1) for q=16 and m=6. These neighborhoods allow the absolute deviations in leg lengths to grow without bound. This example requires no assumption on unverified smaller trees. The verifier also checks every individual length on the exact six-leg target with group sizes (10,8,16,22,32,40), and verifies all bridge ranks and color intervals with group sizes (100000,99997,200002,299999,400001,500001).

## Uniform integer choice for bounded ratios

Take H_0=2000(m+1)^3, K_0=ceil(2R), Q=m(K_0 H_0^(m-1)+1), and B=10^6(m+1)^2 Q^3. Write lambda_i=S_i/S. In the m-1 coordinates other than a maximum, partition the unit cube into H_0^(m-1) cubes of side 1/H_0. Two of the fractional-part vectors for j K_0 lambda, with 0<=j<=H_0^(m-1), lie in the same cube. Their difference gives K between K_0 and K_0 H_0^(m-1), with integers k_i satisfying |K lambda_i-k_i|<=1/H_0. At a maximum take k_i=K. Since K lambda_i>=2, all k_i are positive and q<=Q.

Put X=S/K and A=(sum S_i)/q. Then sum_i |S_i-k_i A|<=2mX/H_0, by first comparing to k_i X and then using q|X-A|<=mX/H_0. Each initial piece size differs from A by at most 6 (since sum f_i<=q and the rounding of W costs less than two). Hence D<=mX/H_0+3q. Also A>=X(1-m/(qH_0)), since q>=m. For S>B, X>=S/Q>10^6(m+1)^2 Q^2, so W>=X/3. Substituting the bounds on D and q shows (1): the coefficient 200(m+1)^2 m/H_0 is below 1/10 and the remaining terms 100(q+1)^2+600(m+1)^2q are below X/10. This proves the claimed reduction.
