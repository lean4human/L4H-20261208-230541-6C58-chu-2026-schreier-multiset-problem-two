# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Chu et al. Problem 2 on recurrences for Schreier-type multisets

## Original statement

    For fixed positive integers $s,p,q$ and each $n\ge 1$, form the multiset with $s$ copies of each of $1,\ldots,n-1$ and one copy of $n$. Let $a_n$ count its distinct submultisets $F$ containing $n$ and satisfying $q\min F\ge p|F|$, where $|F|$ counts multiplicities.
    
    Find a linear recurrence with constant integer coefficients for $(a_n)_{n\ge 1}$, together with an explicit rule for computing its initial values. Put $w_j=q+pj$ for $0\le j\le s$ and $d=q+ps$. Define the $d\times d$ integer matrix $M$, indexed from $0$, by setting $M_{0,k}=1$ when $k+1$ is a weight $w_j$, setting $M_{k+1,k}=1$ along the subdiagonal, and setting all other entries to zero. Show that $P(X)=\det(I_d-XM^q)$ has constant term $1$ and degree at most $d$, and that
    $$
    a_n=-\sum_{i=1}^{d}([X^i]P(X))\,a_{n-i}\qquad(n>d).
    $$
    For $1\le n\le d$, show that the initial values are
    $$
    a_n=\sum_{r=0}^{q-1}c(qn-p-r),
    \qquad
    c(m)=\begin{cases}
    0 & m<0,\\
    1 & m=0,\\
    \displaystyle\sum_{j=0}^{s}c(m-w_j) & m>0 .
    \end{cases}
    $$
    Here $c$ is defined on the integer totals. Each weight is positive, so the recursion determines the required values by increasing total.

## Source or original work

    Hùng Việt Chu, Yubo Geng, Julian King, Steven J. Miller, Garrett Tresch and Zachary Louis Vasseur, Linear Recurrences from Counting Schreier-Type Multisets, Integers 26 (2026), #A53, DOI 10.5281/zenodo.19949535. Journal §5, Problem 2 (printed and PDF p. 20), with the definition of the counting family on p. 19. Its first public preprint gives the same question as Problem 5.1. Section 5 lists five conjectured recurrences for specific triples. The authors identify the s = 1 and q = 1 specializations as covered by [2, Theorem 1.1] and journal Theorem 1, respectively.

## Definitions and assumptions

    $s,p,q$ are arbitrary positive integers and the sequence starts at $n=1$. The submultisets are uncolored. The recurrence uses integer arithmetic, and the arguments of $c$ are integers.
