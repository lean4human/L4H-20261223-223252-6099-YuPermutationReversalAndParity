# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Reversal and parity in Yu’s permutations with prime adjacency tests

## Original statement

    Let $a(n)$ count the permutations $(p_1,\ldots,p_n)$ of $1,\ldots,n$ such that
    $$p_i p_{i+1}+1\ \text{is prime for every }1\le i<n.$$
    Only consecutive entries are tested. Count a permutation and its reversal separately if they differ. Include the empty permutation when $n=0$.
    
    For every $n\ge 2$ the count $a(n)$ is even. In every valid permutation, two odd entries cannot be adjacent. For odd $n$ every valid permutation alternates between odd and even entries.

## Source or original work

    Ethan Yu gives the reversal argument and the parity argument in the first comment of A397619.

## Definitions and assumptions

    The exclusion of adjacent odd entries applies at every size. Alternation is asserted only at odd sizes.
