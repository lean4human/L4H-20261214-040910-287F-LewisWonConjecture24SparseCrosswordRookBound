# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Lewis–Won Conjecture 2.4 on complete rook placements in crossword grids with few black squares

## Original statement

    Let $k=k(n)$ be a sequence of nonnegative integers with $k(n)=o(n)$. Show that for all sufficiently large $n$, every $n\times n$ crossword grid $G$ with exactly $k(n)$ black squares satisfies
    $$
    |\operatorname{RP}(G)|\le B(n,k(n)),\qquad B(n,k)=\frac{n^{4k}}{2^{4k}}(n-3k)!.
    $$
    Show also that there is a sequence of $n\times n$ grids $(G_n)$ whose black-square counts $k(n)$ satisfy $k(n)=o(n)$ and for which
    $$
    \frac{|\operatorname{RP}(G_n)|}{B(n,k(n))}\longrightarrow 1\qquad(n\to\infty).
    $$

## Source or original work

    Joel Brewster Lewis and Robert Won, Non-attacking rook placements on crossword grids, arXiv version one, 2026. Section Two, Conjecture Two dot Four, printed page Six.

## Definitions and assumptions

    Each cell is black or white, with arbitrary black-square positions. A word is a maximal contiguous run of white squares in a row or in a column, including runs of length one. The set $\operatorname{RP}(G)$ consists of subsets of white cells meeting every horizontal and vertical word exactly once. The condition $k(n)=o(n)$ means $k(n)/n\to 0$, so $n-3k(n)$ is nonnegative for sufficiently large $n$.
