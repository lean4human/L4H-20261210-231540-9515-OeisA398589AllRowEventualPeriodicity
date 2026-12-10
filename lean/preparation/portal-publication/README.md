# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Weinstein’s conjecture on eventual periodicity of every OEIS A398589 row

## Original statement

    For each natural number $k$, let $a_k$ be the infinite sequence beginning with $k$. All terms are at least $k$. After any occurrence of a value $x$, that value is banned for the next $x$ positions. At every subsequent position choose the least allowed value. Equivalently, define the row by
    
    $$a_k(0)=k,\qquad a_k(t)=\min\{x\in\mathbb{N}: k\le x,\ \forall s<t,\ a_k(s)=x\Rightarrow s+x<t\}\quad(t>0).$$
    
    Prove the conjecture that every row is eventually periodic.
    
    $$\forall k\in\mathbb{N},\ \exists N,p\in\mathbb{N},\ p>0,\ \forall t\ge N,\ a_k(t+p)=a_k(t).$$

## Source or original work

    Joshua B. Weinstein, OEIS A398589 (September 8, 2026), COMMENTS, second conjecture. The sequence definition and OFFSET specify the row rule and starting indices.

## Definitions and assumptions

    Natural numbers include zero. The time index $t=0$ corresponds to OEIS column 1. Each row is continued indefinitely under the least-allowed-value rule. The OEIS entry displays a finite truncation through the first full period whenever the row is eventually periodic.
