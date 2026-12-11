# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Classification of pretty good state transfer in double blow-ups of paths

## Original statement

    Determine all admissible triples of integers $t,r,u$ for which pretty good state transfer (PGST) occurs between the two copies of vertex $u$ in the double blow-up of the path $P_n$, where
    
    $$n=2^t r-1,\qquad t\ge 2,\qquad r\text{ is an odd prime},\qquad 1\le u\le n,\qquad 2^{t-1}\mid u.$$
    
    Let $B$ denote this double blow-up and $A_B$ its adjacency matrix. The fixed TrureTuring dossier proposes the following arithmetic answer to the authors' classification question. Prove or disprove the proposed equivalence uniformly over every admissible triple.
    
    $$\left(\exists s:\mathbb N\to\mathbb R,\;\lim_{k\to\infty}\left|\bigl(\exp(i s(k) A_B)\bigr)_{(0,u),(1,u)}\right|=1\right)\iff 2^t\mid u.$$
    
    The sufficiency and necessity of this divisibility condition together would give the complete set of requested parameters and vertices.

## Source or original work

    Bikash Bhattacharjya, Hermie Monterde and Hiranmoy Pal, Quantum walks on blow-up graphs, Journal of Physics A: Mathematical and Theoretical, volume 57, article 335303 (2024). Section Twelve, page thirteen, second question in the paragraph on the path conjecture. Fixed arXiv version two.

## Definitions and assumptions

    The path $P_n$ has vertex set $\{1,\ldots,n\}$, with an edge between consecutive integers. The double blow-up $B$ has vertex set $\{0,1\}\times\{1,\ldots,n\}$, and $(a,v)$ and $(b,w)$ are adjacent exactly when $|v-w|=1$. Its adjacency matrix has entries equal to one on adjacent pairs and zero otherwise. The continuous-time quantum walk is $U_B(s)=\exp(isA_B)$ for real $s$, where $i$ is the imaginary unit. PGST is the existence of a sequence of real times along which the modulus of the indicated transition entry tends to one. All vertex labels use the source's one-based convention. The divisibility by $2^{t-1}$ is a hypothesis, and the divisibility by $2^t$ is the proposed classification condition.
