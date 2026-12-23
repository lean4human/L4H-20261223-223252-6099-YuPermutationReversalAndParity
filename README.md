# Reversal and parity in Yu’s permutations with prime adjacency tests

## Original statement

Let $a(n)$ count the permutations $(p_1,\ldots,p_n)$ of $1,\ldots,n$ such that
$$p_i p_{i+1}+1\ \text{is prime for every }1\le i<n.$$
Only consecutive entries are tested. Count a permutation and its reversal separately if they differ. Include the empty permutation when $n=0$.

For every $n\ge 2$ the count $a(n)$ is even. In every valid permutation, two odd entries cannot be adjacent. For odd $n$ every valid permutation alternates between odd and even entries.

## Source or original work

Ethan Yu gives the reversal argument and the parity argument in the first comment of A397619.

## Definitions and assumptions

The exclusion of adjacent odd entries applies at every size. Alternation is asserted only at odd sizes.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Permutations with each adjacent product one less than a prime

https://raw.githubusercontent.com/oeis/oeisdata/9b59c758280f870fb681f548fc4827e5ee2fc91c/seq/A397/A397619.seq

Paper 6b2bac1fca2843b0b399677b / 4 / root

SHA-256: 1195b86ea33071a52a089b0151da8a6ea8c845a71463c8d40f84faf02fcb52c9

Ethan Yu, OEIS A397619, revision twenty five, lines five and six, first three sentences of the comment, reversal and parity.

%N A397619 Number of permutations p of [n] such that p(i)*p(i+1) + 1 is prime for all 1 <= i <= n-1.
%C A397619 Since reversals are counted separately, a(n) is even for n>=2. No two odd numbers can be adjacent, as odd * odd + 1 is even and greater than 2. Therefore for odd n the permutation alternates parity.
