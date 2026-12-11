# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Counting layered degeneracy graphs up to relabeling

## Original statement

    For every such layer profile, how many degeneracy graphs are there up to relabeling? Write $N(D_1,\ldots,D_L)$ for this number. The following explicit counting formula is the Lean target for the question.
    
    For permutations $p$ and $q$ of the parent and child layers respectively, write $\mathcal C(p)$ and $\mathcal C(q)$ for their sets of cycles, including singleton cycles. Regard each cycle as its vertex set. For $S\subseteq\mathcal C(p)$ let $U_S=\bigcup_{C\in S}C$. Define
    $$
    B(p,q)=\sum_{S\subseteq\mathcal C(p)}
      (-1)^{|\mathcal C(p)|-|S|}
      \prod_{C\in\mathcal C(q)} \bigl|\{y\in U_S:p^{|C|}(y)=y\}\bigr|.
    $$
    Show that
    $$
    N(D_1,\ldots,D_L)\prod_{i=1}^{L} D_i!
    =\sum_{(\sigma_1,\ldots,\sigma_L)\in\prod_{i=1}^{L}\mathfrak S_{D_i}}
      \prod_{i=1}^{L-1} B(\sigma_i,\sigma_{i+1}).
    $$
    Here $\mathfrak S_{D_i}$ is the symmetric group on $[D_i]$, and an empty product equals one. The formula also counts every initial segment of a layer profile by applying it to that segment.

## Source or original work

    Garreth Kemp and Sanjaye Ramgoolam, Gauge-string duality, monomial bases and graph determinants, arXiv preprint, version two, March 7, 2026. Section Seven, subsection One, final paragraph on page twenty-five.

## Definitions and assumptions

    Fix any positive integer $L$ and any sequence of positive integers $D_1<\cdots<D_L$. Write $[D_i]=\{1,\ldots,D_i\}$. A graph with these layer sizes is specified by surjections $f_i:[D_{i+1}]\to[D_i]$ for $1\le i<L$, each sending a vertex to its parent. In the paper the first collection of fiber sizes is recorded in weakly increasing order as a partition, and the subsequent collections are recorded as compositions. For $L=1$ there are no parent maps.
    
    Count the underlying graph structures. Two families $(f_i)$ and $(g_i)$ represent the same structure if there are permutations $\sigma_i$ of $[D_i]$ for all $1\le i\le L$ with $\sigma_i\circ f_i=g_i\circ\sigma_{i+1}$ for every $i<L$. This relabeling preserves the layers and the parent edges.
