# The six-arm contraction and the sixth subdivision site

**Lemma.** Let 1<=u1<=...<=u6 be integers, with u1>=2. A spider with leg lengths

    2u1-1, 2u2, 2u3, 2u4, 2u5, 2u6

is graceful. If u6<u1+u2 it has a graceful order with its hub at zero.

**Long largest leg.** Suppose u6>=u1+u2. The first two legs form a path of order 2(u1+u2) with its hub as a marked vertex. It has an alpha labeling with that vertex zero by [the path zero theorem](https://arxiv.org/html/2605.14295v2), and its index is u1+u2-1 since its two classes have the same size. Attach the leg of length 2u6. This gives an alpha labeling still with zero at the hub by [Panpa, Imnang and Wasuanankul, Theorem 3.1](https://doi.org/10.1155/jama/5826777): the length exceeds twice the index, and is even so it avoids the odd exception. The remaining three legs have a graceful order centered at zero by Theorem 3.2 in the same paper. Identify the two zero vertices. More explicitly, invert both bands of the alpha component so its hub is the highest low rank, say h. Translate the ordinary component by h and raise the alpha component's high band by the ordinary component's edge count. The hub is the shared rank; the ordinary lengths occupy the initial interval and the alpha lengths the rest.

**Remaining lengths.** Use six paths on respectively 2a,2b,2c,2d,2e,2f vertices, with widths in order

    (a,b,c,d,e,f) = (u1,u2,u5,u4,u6,u3).

The first includes the hub as an endpoint, and all five others exclude it. Write W=a+b+c+d+e+f. In the full rank interval [0,2W-1], split the ranks into consecutive blocks of widths

    a,b,c,d,e,f,f,e,d,c,b,a.

Give each path the pair of blocks at its depth from the two ends. An alpha order of an even-order path allows any endpoint rank in a chosen block by [Cattell's endpoint theorem](https://doi.org/10.1016/j.disc.2007.03.046). Its internal differences are one through its order minus one, increased by the number of positions strictly between its two blocks. The missing lengths are exactly twice the five nontrivial suffix sums of (a,b,c,d,e,f), excluding the whole sum. This also follows by lining up the six internal intervals from inside to outside.

Put the hub at x in the first block. For the five missing lengths in decreasing order, put the corresponding endpoint of the added leg at x plus that length, in physical block 10,8,6,4,2 respectively, numbering blocks from zero. These give exactly one endpoint in every noncentral packet. The necessary and sufficient interval for x is lower-inclusive and upper-exclusive with ends

    lo=max(0,a-b,a+b-c-d,a+b+c-d-e-f,a+b+c+d-2e-2f,a+b-2f),
    hi=min(a,a+b-c,a+b+c-d-e,a+b+c+d-e-2f,a+b+c-2f).

Each pair of bounds is obtained by subtracting the required length from that physical block's two boundaries. In this order lo=0 and hi>=u1+u2-u6 on the sorted cone u6<=u1+u2. For an explicit verification decompose the vector u into the following generators. Give the all-ones vector coefficient u1+u2-u6. Give (0,1,1,1,1,1) coefficient u2-u1. For i=2,...,5 give the vector with i initial ones followed by twos coefficient u_(i+1)-u_i. The coefficients are nonnegative and add coordinatewise to the stated u. On the all-ones vector the displayed bounds give (0,1); on each of the other five generators they give (0,0). The maximum of the linear lower bounds is subadditive and the minimum of the upper bounds is superadditive. This proves the inequalities. For u6<u1+u2 the integer x=0 works, verifying both the rooted conclusion and ordinary gracefulness. Equality was covered by the long-leg construction.

**Application.** For **any six specified edges of any fixed tree**, only finitely many choices of independent subdivision lengths fail to give graceful trees. No bound on length ratios is required. The six-site corollary of four_leaf_pattern_arbitrary_subdivisions.md leaves only the case of a six-star pattern with all six lengths on the largest scale. In that case choose all six approximating piece counts k_i even and at least six, by doubling the simultaneous approximation at half the original tolerance. Choose the central group to have the smallest k_i and take the branching component as root. This choice can be made after approximating the limiting relative lengths: moving the root component between groups changes the actual group totals by only o(S), already allowed by the size correction estimates. The quotient leg lengths are k_i at the five other groups and k_i-1 at the central group. The lemma supplies exactly the required graceful contraction; the previously verified five_arbitrary_subdivision_sites.md expansion restores all six paths. This proves the assertion, without asserting a general theorem for six-leg spiders of every parity or a general proof of GTC.
