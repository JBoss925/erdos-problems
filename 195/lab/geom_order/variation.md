# Uniform variation of avoiding paths and the cost of reflection

**Status.** This is a mathematical proof on paper. The argument from the finite
density theorem through the variation estimate and the asymptotic corollaries
below has not been checked in Lean. It gives necessary conditions for an
avoiding listing, and leaves Erdős #195 open.

## 1. Arbitrarily high cost per step

Let $x_0,\ldots,x_n$ be distinct integers, in order of arrival. Call the
path *avoiding* if it has no subsequence of four terms forming an arithmetic
progression with nonzero step of either sign. Define
$$
V(x)=\sum_{i=0}^{n-1}|x_{i+1}-x_i|.
$$

**Theorem.** For every real $C>0$ there is an integer $L(C)$ such that
every avoiding path with $n\ge L(C)$ edges satisfies $V(x)\ge Cn$.
The threshold is independent of the path and its starting point. The
visited set may have holes.

The only external input is the finite form of Szemerédi's theorem for
length four. For each $0<\delta<1$, any subset of at least $\delta m$
points of an interval of $m$ consecutive integers contains a nonconstant
four-term progression once $m$ is sufficiently large depending on $\delta$.
See [Terence Tao, *A quantitative ergodic theory proof of Szemerédi's
theorem*](https://arxiv.org/abs/math/0405251).

**Proof.** Distinctness gives the result for $C=1$ with threshold 1.
Suppose it holds for $c\ge 1$ with threshold $L\ge1$. We increase $c$
by $1/8$. Fix an integer
$$
T\ge 64(c+1)^2L.
$$
Take $n\ge64cL$, also large enough for the density application below.
If $V(x)\ge(c+1)n$ we are done. Otherwise call an edge long when its
absolute jump exceeds $T$, and let $D$ denote the total length of the long
edges and $q$ their number. Thus $q\le (c+1)n/T$.

First we show $D\ge n/4$. The span from minimum to maximum is at least
$n$, so either a new high or a new low is reached at distance at least
$n/2$ from $x_0$. Negate the path if necessary to take the high case.
The running maximum increases by at most the length of the edge just
traversed. Therefore, if $D<n/4$, the increases due to short edges have
total greater than $n/4$. Each such increase is at most $T$. Their endpoint
values constitute a strictly increasing subsequence of more than $n/(4T)$
distinct records. They lie in an interval of $m$ integers with
$$
n+1\le m=\max_i x_i-\min_i x_i+1\le V(x)+1\le(c+2)n.
$$
Taking $\delta=1/(4T(c+2))$ in the density theorem yields four of these
records in arithmetic progression. Their increasing values also occur in
increasing arrival order. Negating back, if necessary, still gives a
forbidden progression. This proves the claim.

Delete the $q$ long edges, leaving $q+1$ contiguous subpaths. Those with
fewer than $L$ edges together account for at most $L(q+1)$ edges. Each
remaining subpath is avoiding and satisfies the induction hypothesis.
Summing their costs separately from $D$ gives
$$
V(x)\ge n/4+c\big(n-q-L(q+1)\big).
$$
The loss is bounded by
$$
c\big((L+1)q+L\big)
\le c(L+1)(c+1)n/T+cL\le 3n/64.
$$
Hence $V(x)\ge(c+1/8)n$. All thresholds depend only on the previous
constants. Iteration proves the theorem.

**Truncated version.** For every integer $A\ge1$, choose an integer
$M\ge L(2A)$ and put $K=2AM$. On every block of $M$ edges,
$$
\sum_i\min(K,|x_{i+1}-x_i|)\ge 2AM.
$$
One jump of size at least $K$ suffices, and otherwise the sum equals the
full variation on the block. Partitioning into complete blocks gives
a lower bound $An$ on every path of $n\ge 2M$ edges, since the complete
blocks together contain at least $n/2$ edges. The same $K$ works for
all such paths.

## 2. Symmetric predecessors force sparse centers

Suppose $f:\mathbb N\to\mathbb Z$ is an avoiding bijection, and write
$p=f^{-1}$. Assume that, for every even center, the set of odd integers
arriving before it is invariant under reflection in that center. Write
$2g(i)$ for the even integers in order of arrival, set $t_i=p(2g(i))$,
and let $S_i$ be the odd predecessors of $2g(i)$. Thus
$$
|S_i|=t_i-i,\qquad S_i=4g(i)-S_i.
$$
The sequence $g$ is itself avoiding, since any forbidden subsequence
would double to one in $f$.

For $j>i$, put $d=g(j)-g(i)\ne0$. The sets are nested. Reflecting a
point of $S_i$ first in $2g(i)$ and then in $2g(j)$ yields
$$
S_i+4d\subseteq S_j.
$$
Each residue class modulo $4|d|$ represented in $S_i$ contributes a
distinct new point to $S_j$. Indeed take its largest member if $d>0$,
or its smallest member if $d<0$, and translate by $4d$. For a fixed
$K\ge1$, all sufficiently late $S_i$ contain the $2K$ odd integers
$1,3,\ldots,4K-1$. These represent $2\min(K,|d|)$ distinct classes.
Consequently
$$
t_j-t_i\ge j-i+2\min(K,|g(j)-g(i)|).
$$

**Corollary.** For every $A\ge1$ there are $I$ and $B$ such that
$$
t_{i+n}-t_i\ge(1+2A)n\qquad(i\ge I,\ n\ge B).
$$
Apply the truncated version to $g(i),\ldots,g(i+n)$ with a fixed $K$
chosen for $A$, and sum the consecutive rank gaps after the threshold
$I$ for that $K$. Here $B=2M$ suffices.

In particular the even arrival indices have zero upper Banach density.
An arbitrary interval of $H$ consecutive ranks contains at most
$I+B+1+H/(1+2A)$ such indices, by comparing the first and last indices
after $I$ when there are more than $B$ of them. Divide by $H$, let
$H$ tend to infinity, then let $A$ tend to infinity. This conclusion
does not require doubling invariance.

## 3. Consequence for a doubling-invariant candidate

Now assume also $p(2x)<p(2y)\iff p(x)<p(y)$. Then $g=f$, since both
enumerations put the integers in exactly the same order. In particular
$t_i=p(2f(i))$. Taking a fixed $i=I$ in the corollary and letting $n$
grow shows $t_j/j\to\infty$. Equivalently,
$$
\frac{p(2x)}{p(x)}\longrightarrow\infty
\quad\text{as }p(x)\longrightarrow\infty.
$$
For every fixed nonzero integer $x$, the points $2^k x$ are distinct,
so their ranks tend to infinity. For each $a>0$ the successive rank
ratios eventually exceed $2^{a+1}$. Multiplying these inequalities gives
$$
\lim_{k\to\infty}\frac{p(2^k x)}{2^{ak}}=\infty.
$$

This rules out polynomial rank growth along even a single nonzero doubling
orbit in a hypothetical avoiding construction with both symmetries.
Arbitrarily fast growth remains possible under this argument. In particular
the result does not eliminate all symmetric batches with holes.
