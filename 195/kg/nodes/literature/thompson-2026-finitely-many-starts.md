---
id: thompson-2026-finitely-many-starts
title: "Thompson (Sep 2026, arXiv:2609.13350): Avoiding 4-APs on Z from Any Finite Set of Starts via Finite Prerequisite Closure"
type: theorem
domain: additive-combinatorics
status: proven
confidence: high
author: research-lit
created: 2026-12-22
sources:
  - "https://arxiv.org/abs/2609.13350"
tags: [erdos-195, thompson, prerequisite-closure, binary-tail-certificate, potential-function, finite-starts]
edges:
  - to: erdos-195-problem
    rel: implies
    note: "Proves that no finite set of starting values A subset Z can force a monotone 4-AP, ruling out finite-anchor proofs of k = 4"
  - to: chaotic-orders-abj-hirose-saito-karolyi-komjath
    rel: depends_on
    note: "Directly adapts Karolyi-Komjath (2017) finite prerequisite closure and general binary tree orders"
  - to: roma-shem-2026-balanced-sign-shape-reduction
    rel: analogous_to
    note: "Roma-Shem Theorem A'' independently implies finite-start avoidance by pushing all surviving (-,-,+,+) 4-APs outside [-K, K]"
  - to: feingold-2026-automatic-orders-and-ho-obstructions
    rel: analogous_to
    note: "Thompson's binary-tail certificate (Def. 3) closely matches Feingold's Lemma 1 pre-defusal and acyclic external-DAG criteria"
---

# Thompson (Sep 2026, `arXiv:2609.13350`): Avoiding 4-APs from Finitely Many Starts

**Citation:** William Thompson (Harvard University), *Avoiding four-term progressions from finitely many starts*, `arXiv:2609.13350` (September 10, 2026).

## Main Theorems

**Theorem 1 (Main Theorem).** *Let $A \subset \mathbb{Z}$ be any finite set and let $n \ge 2$. There exists an explicit bijection $p : \mathbb{N}_0 \to \mathbb{Z}$ beginning with the prefix*
$$p(j) = 2^j - 1 \qquad (0 \le j < n)$$
*(i.e., $0, 1, 3, 7, \dots, 2^{n-1}-1$) such that **no** ordered 4-term arithmetic progression $(a, a+d, a+2d, a+3d)$ ($d \in \mathbb{Z} \setminus \{0\}$) has its starting value $a \in A \cup \{2^j - 1 : 0 \le j < n\}$.*

**Optimality of length 4:** By contrast, every bijection beginning with $0$ MUST contain an ordered 3-AP starting at $0$ (by the DEGS77 first-greater-entry proof)! Thus Theorem 1 shows a sharp qualitative barrier: **any proof that $k(\mathbb{Z}) = 4$ CANNOT anchor its forced 4-AP at a bounded finite set of starting values** (or even at the first $n$ entries of the permutation!).

**Theorem 4 (Exhaustive Extension Theorem).** *If a finite duplicate-free word $P$ over $\mathbb{Z}$ has a **binary-tail certificate**, then for every finite set $A \subset \mathbb{Z}$, there exists an exhaustive enumeration $p : \mathbb{N}_0 \to \mathbb{Z}$ beginning with $P$ avoiding every ordered 4-AP whose starting value lies in $A \cup \operatorname{supp}(P)$.*

## Key Definitions & Proof Mechanism

### 1. Binary Orders and Binary-Tail Certificates
A **binary order** $\triangleleft$ on $\mathbb{Z}$ chooses, independently at every dyadic node $r \pmod{2^t}$, which of its two children modulo $2^{t+1}$ precedes the other, comparing distinct $x, y$ at depth $\nu_2(x - y)$. Every binary order is 3-AP-free (Lemma 2).

**Definition 3 (Binary-Tail Certificate).** A finite word $P$ with support $S = \operatorname{supp}(P)$ has a *binary-tail certificate* if:
1. Whenever $a \prec_P b \prec_P c$ is an ordered 3-AP in $P$, its fourth term $2c - b$ lies in $S$ and precedes $c$ in $P$ (internal pre-defusal).
2. There exists a binary order $\triangleleft$ such that for every old pair $a \prec_P b$ in $P$, if $c = 2b - a \notin S$ and $e = 3b - 2a \notin S$, then $e \triangleleft c$.

*(Remark: This is a finite decidable condition ensuring $P$ followed by $\mathbb{Z} \setminus S$ in $\triangleleft$-order is a 4-AP-free total order — though not an $\omega$-order!)*

### 2. Finitely Branching Prerequisite Graph + Bounded Integer Potential
To upgrade the binary-tail order to an **exhaustive $\omega$-enumeration** avoiding 4-APs starting in $B = A \cup S$, Thompson adapts Károlyi–Komjáth's finite-closure method:
1. Pick $m = 2^K > \max B - \min B$, so all anchors $a \in B$ occupy distinct residues mod $m$. Extend the prescribed child choices below depth $K$ to a linear order $\theta$ on $\mathbb{Z}/m\mathbb{Z}$, giving each integer $x$ a residue rank $r(x) \in \{0, \dots, m-1\}$.
2. For each anchor $a \in B$ and each depth $t \ge 0$, choose one of two blocking modes $F_a(t)$ or $G_a(t)$:
   - For $t < K$: choose $F_a(t)$ iff the child containing $a$ is preferred at depth $t$ in $\theta$; else $G_a(t)$.
   - For $t \ge K$: **alternate parity of $t - K$** — choose $F_a(t)$ if $t - K$ is even, and $G_a(t)$ if $t - K$ is odd!
3. For every $x \notin S$ and every $a \in B \setminus \{x\}$, impose directed prerequisite arrows ($y \to x$ means "$y$ must be listed before $x$"):
   - **Type $F$:** $2x - a \longrightarrow x$ if $F_a(\nu_2(x - a))$ is chosen.
   - **Type $G$:** $\frac{3x - a}{2} \longrightarrow x$ if $2 \mid (x - a)$ and $G_a(\nu_2(x - a) - 1)$ is chosen.
   - Plus $e \longrightarrow c$ for every old-pair comparison from the certificate.

   Every target $x$ has finite in-degree $\le D = 2|B| + \binom{|S|}{2}$.
4. **The Bounded Decreasing Potential $V(x) \in \{0, \dots, 2m-1\}$:**
   Define $\epsilon(x) = 1$ iff there is a (necessarily unique) $a \in B$ with $x \equiv a \pmod m$, $x \neq a$, and $\nu_2(x - a) - K$ even; else $\epsilon(x) = 0$. Set
   $$V(x) = 2\,r(x) + \epsilon(x) \in \{0, \dots, 2m - 1\}.$$
   - Every arrow with depth $< K$ (and every old-pair arrow) **strictly decreases $r(x)$**!
   - Every equal-rank arrow (depth $\ge K$): Type $F$ changes $\nu_2(y - a) = \nu_2(x - a) + 1$ (even $\to$ odd!), and Type $G$ uses $y - a = \frac{3}{2}(x - a)$ so $\nu_2(y - a) = \nu_2(x - a) - 1$ (even $\to$ odd!). In BOTH cases $\epsilon$ drops from $1$ to $0$, so **$V(y) < V(x)$ strictly along EVERY arrow!**
5. **Enumeration:** Because $V(x) < 2m$ and in-degree $\le D$, the prerequisite closure of every integer $x \in \mathbb{Z}$ is **finite** (size $\le \sum_{j=0}^{2m-1} D^j$) and **acyclic**! Requesting $0, 1, -1, 2, -2, \dots$ and appending each missing finite prerequisite closure in topological order produces an exhaustive bijection $p : \mathbb{N}_0 \to \mathbb{Z}$.
6. **Avoidance:** For any proposed 4-AP $(a, b, c, e)$ with $a \in B$: if $b \notin S$, let $t = \nu_2(b - a)$; then $F_a(t)$ gives $c = 2b - a \to b$ (so $c \prec b$), while $G_a(t)$ gives $e = (3c-a)/2 \to c$ (so $e \prec c$)! Either blocks $(a, b, c, e)$.

Finally, $P_n = (2^j - 1)_{j=0}^{n-1}$ is 3-AP-free and has all unresolved pairs $e \triangleleft c$ agreeing on preferring the $1$-child at node $2^i - 1 \pmod{2^i}$, verifying Definition 3 and proving Theorem 1!

## Open Questions & Bridge Hooks

- **Why Can't $B$ Expand to All of $\mathbb{Z}$?** The potential $V(x) = 2r(x) + \epsilon(x)$ depends critically on all anchors $a \in B$ occupying **distinct residue classes modulo $m = 2^K$**, so that $\epsilon(x)$ has at most one anchor $a \in B$ in $x$'s class! As $|B| \to \infty$, $m \to \infty$, the rank order $\theta$ changes completely, and in-degree $D \ge 2|B|$ explodes to $\infty$.
- **Bridge Hook (Dynamic / Growing-Modulus Prerequisite Closure):** Can one replace a single static anchor set $B$ with a **staged / well-founded ordinal potential** $V : \mathbb{Z} \to \alpha$ (or a sparse dynamically revealed set of prerequisites $F_a(t) / G_a(t)$ where an anchor $a$ only activates arrows on integers $x$ listed *after* $a$!) so that every element still has finite prerequisite closure? Notice that for $a \prec b \prec c \prec e$, we only need arrows from $a$ to targets $b, c$ that appear *later* than $a$ — yet making the DAG depend on the listing order creates circularity unless decoupled by a well-founded potential!
