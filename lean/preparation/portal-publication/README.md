# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Ordinary Burning under Bose Tripling of Steiner Triple Systems

## Original statement

    Let $H=(V,\mathcal B)$ be a finite nonempty Steiner triple system. For distinct $x,y\in V$, write $x*y$ for the third point of the unique block containing them.
    
    In ordinary burning, start with no burned points. Each round chooses one source outside the previously burned set and simultaneously adds the third point of every block whose other two points were already burned. A point reached by propagation in that round may also be chosen as its source. Let $b(H)$ be the minimum number of rounds needed to burn all of $V$.
    
    For a subsystem $K$, let $b_L(K)$ be the smallest size of an initial set of points of $K$ whose closure under pair completion is all of $K$. Call $H$ nondegenerate if every inclusion-maximal nonempty proper subsystem $K$ satisfies $b_L(K)=b_L(H)-1$.
    
    The Bose tripling $\operatorname{Bose}(H)$ has point set $V\times\mathbb Z/3\mathbb Z$. Its blocks are $\{(x,0),(x,1),(x,2)\}$ for $x\in V$ and $\{(x,i),(y,i),(x*y,i+1)\}$ for distinct $x,y\in V$ and $i\in\mathbb Z/3\mathbb Z$.
    
    For each such nondegenerate $H$, does $b(H)<b(\operatorname{Bose}(H))$ imply that $H$ is isomorphic to a projective triple system $\mathrm{PG}(d,2)$ or an affine triple system $\mathrm{AG}(e,3)$ for some nonnegative dimension $d$ or $e$? In the projective model the points are the nonzero vectors of $\mathbb F_2^{d+1}$ and a distinct pair is completed by $x+y$. In the affine model the points are the vectors of $\mathbb F_3^e$ and the completion is $-x-y$.

## Source or original work

    Andrea C. Burgess, Peter H. Danziger, Caleb W. Jones, Trent G. Marbach, and David A. Pike, Burning Steiner Triple Systems, arXiv:2608.25627v1 (2026). §5, p. 19, the tripling part of the paragraph beginning “Theorems 4.7 and 4.8 also show”, with tripling taken as the Bose construction cited immediately before it ([20], Construction 2.17).

## Definitions and assumptions

    The input is a finite nonempty, nondegenerate Steiner triple system.
