# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    García Fernández–Paletta–Retore Conjecture 3b on open-boundary circuit depth with three types of inhomogeneity

## Original statement

    Let $m\ge 2$ and $1\le \rho_+\le m-1$ be integers. Consider the open chain with $N=3m-1$ sites and exactly $\kappa_-=m$ entries of type $-\kappa$ and $\rho_+$ entries of type $\rho$. Is the minimum gate-layer depth of $M=t(\kappa)$ over the admissible placements equal to $4$, attained by the placement in Eq. (76)?
    $$
    \vec n=(N-1,N-4,\ldots,4,1),
    \qquad
    \vec n^\rho=(3\rho_+,3\rho_+-3,\ldots,6,3).
    $$
    Here $\vec n$ and $\vec n^\rho$ list the sites assigned $-\kappa$ and $\rho$, respectively, in decreasing order. The claimed placement must admit a four-layer schedule, and every admissible placement with the same counts must require at least four layers.

## Source or original work

    Miguel García Fernández, Chiara Paletta and Ana L. Retore, Open-boundary integrable quantum circuits with different geometries, arXiv:2607.02093v1 (2 July 2026). §3.3.1, p. 26, Conjecture 3b and Eq. (76). The depth-four value is stated for this case on pp. 27–28, and Figure 16 illustrates m = 4.

## Definitions and assumptions

    The inhomogeneities are the three distinct values $+\kappa,-\kappa,\rho$. The positions are numbered $1,\ldots,N$. Site $N$ carries $+\kappa$ or $-\kappa$ as in Eq. (71) and footnote 14, and every position outside the two lists carries $+\kappa$.
    
    Use the gate geometry of the double-row transfer matrix at $\kappa$, as given by Eq. (35) for $\theta_N=+\kappa$ and Eq. (47) for $\theta_N=-\kappa$. In left-to-right product order, first take one gate on each bond $(i,i+1)$ whose $\theta_i$ is $-\kappa$ or $\rho$, in decreasing order of $i$. Next take $K_1^R(\kappa)$, then one gate on each bond whose $\theta_i$ is $+\kappa$ or $\rho$, in increasing order of $i$. Each list of bonds uses $1\le i<N$. The boundary gate $\widetilde K_N^L(\kappa)$ goes at the right end of the product for $\theta_N=+\kappa$ and at the left end for $\theta_N=-\kappa$. A $\rho$ bond contributes a gate to each product.
    
    The depth is the least number of sequential layers for these gate occurrences. A bulk gate uses its two indicated sites and each boundary gate uses its indicated endpoint. Gates sharing a site must retain their time order. The rightmost factor acts first. The Lean target uses product order, which gives the same depth by reversing the layer numbers.
