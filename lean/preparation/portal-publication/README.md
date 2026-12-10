# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kurkov’s Conjecture 1 on Divisor Propagation in OEIS A386381

## Original statement

    Let $T(n,j)$ be the triangle A386363 with $0\le j\le n$. The initial value is $T(0,0)=1$. For $n\ge 1$, the boundary values are $T(n,0)=0$ and $T(n,1)=T(n-1,n-1)$. For $2\le j\le n$, set
    $$
    T(n,j)=T(n,j-1)+(n-2)T(n-1,n-j).
    $$
    Define $a(n)=T(n,n)$, the sequence A386381.
    
    Is it true that for all nonnegative integers $k,m$ and every positive integer $d$,
    $$
    d\mid a(k)\quad\Longrightarrow\quad d\mid a(k+md)?
    $$
    In particular, the conjecture states that $a(k)\mid a(k+ma(k))$ for all nonnegative integers $k,m$.

## Source or original work

    Mikhail Kurkov, The On-Line Encyclopedia of Integer Sequences, A386381 (2025). A386381, revision #41 (3 December 2026), FORMULA, the paragraph headed “Conjecture 1,” including the sentence beginning “In particular.” See FORMULA and the Maple and Python listings for the triangle recurrence.

## Definitions and assumptions

    The sequence starts at $n=0$ with $a(0)=1$. The divisor $d$ is a positive integer, and the indices $k$ and $m$ can be zero.
