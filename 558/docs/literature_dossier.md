# Literature & Frontier Dossier: Erdős Problem #558 ($R_k(K_{s,t})$)

> **Compiled:** 2026-12-22  
> **Scope:** Complete audit of `erdosproblemaday.com/problem/558` (including 2026 report & verified submissions), `erdosproblems.com/558`, Google DeepMind's `FormalConjectures/ErdosProblems/558.lean`, published literature through 2026 (including Radziszowski's *Dynamic Survey of Small Ramsey Numbers*, Revision #18, April 24, 2026), and actionable open-frontier targets.

---

## 1. Authoritative Statement & Formalization

- **Source:** P. Erdős, *Some new problems and results in graph theory and other branches of combinatorial mathematics*, Combinatorics and Graph Theory (Calcutta, 1980), Lecture Notes in Math. 885 (1981), 9–17 (`[Er81c]`). Listed as Problem #27 in Ramsey Theory in the Erdős graphs collection and tracked at [erdosproblems.com/558](https://www.erdosproblems.com/558) (last edited 2026-02-08; 0 forum comments, 0 proof claims; prize: none; status in `teorth/erdosproblems`: `OPEN`).
- **Statement:** Let $R_k(G)$ denote the minimal $m$ such that if the edges of $K_m$ are $k$-coloured then there is a monochromatic copy of $G$. Determine
  $$R_k(K_{s,t})$$
  for positive integers $k, s, t$, where $K_{s,t}$ is the complete bipartite graph with parts of sizes $s$ and $t$.
- **DeepMind Lean 4 Formalization** (`FormalConjectures/ErdosProblems/558.lean`):
  ```lean
  theorem erdos_558 :
      let R : ℕ → ℕ → ℕ → ℕ := erdos_558.answer
      ∀ k ≥ 1, ∀ s ≥ 1, ∀ t ≥ 1,
        IsLeast {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
          ∃ i, completeBipartiteGraph (Fin s) (Fin t) ⊑ C.labelGraph i} (R k s t)
  ```
- **Terminology Warning:** Problem #558 concerns **ordinary (host $K_m$) multicolor Ramsey numbers** for complete bipartite graphs $K_{s,t}$. A distinct literature studies *"bipartite Ramsey numbers"* $BR_k(K_{s,t})$ where the host graph is $K_{m,m}$; results for $BR_k$ do **not** apply here. Also note a convention hazard in the literature: Alon–Rónyai–Szabó (1999) define $R_k(G)$ as the *maximum* $m$ admitting a $G$-free $k$-coloring (off by 1 from Erdős's *minimum* $m$ forcing $G$). Throughout this dossier we strictly follow Erdős's / DeepMind's convention (minimum $m$ forcing monochromatic $K_{s,t}$).

---

## 2. Full Audit of 2026 `erdosproblemaday.com/problem/558` Activity

### 2.1 Site Working Report (`/report/558`, Wave 6b, July 27, 2026 — `PARTIAL`)
- **Main rigorous theorem:**
  $$20 \le R_3(K_{2,3}) \le 22.$$
- **Lower bound ($R_3(K_{2,3}) \ge 20$):** Explicit cyclotomic 3-coloring of $K_{19}$ on $\mathbb{Z}_{19}$ via the three nonzero cubic-residue cosets:
  $$S_0 = \{1,7,8,11,12,18\}, \quad S_1 = \{2,3,5,14,16,17\}, \quad S_2 = \{4,6,9,10,13,15\}.$$
  Each $S_c$ is negation-closed ($S_c = -S_c$), giving a well-defined undirected edge coloring $c(\{x,y\}) = i \iff x - y \in S_i$. Each color class is $6$-regular with $57$ edges. Exact autocorrelation counts $\nu_c(d) = |S_c \cap (d + S_c)|$ lie in $\{1, 2\}$ (codegree histogram $\{1: 57,\ 2: 114\}$ per color), so no pair of vertices has $3$ common monochromatic neighbors — hence no monochromatic $K_{2,3}$.
- **Upper bound ($R_3(K_{2,3}) \le 22$):**
  1. *Wedge double-counting:* In any $K_{2,3}$-free 3-coloring of $K_n$, every vertex pair has codegree $\le 2$ in each color, so
     $$\sum_{v} \sum_{c=0}^2 \binom{d_c(v)}{2} = \sum_{c=0}^2 \sum_{\{x,y\}} \operatorname{codeg}_c(x,y) \le 6\binom{n}{2}.$$
     By convexity of $\binom{x}{2}$, for $n = 23$ the per-vertex minimum is $\binom{8}{2} + 2\binom{7}{2} = 70 > 66 = 6\binom{23}{2}/23$, proving $R_3(K_{2,3}) \le 23$.
  2. *Spectral equality obstruction at $n = 22$:* At $n = 22$, both sides equal $63$ per vertex, forcing every color class to be $7$-regular with every distinct pair having **exact** codegree $2$. Its adjacency matrix $A$ satisfies $A^2 = 5I + 2J$. The all-ones vector has eigenvalue $7$, while on $1^\perp$ every eigenvalue is $\pm\sqrt{5}$. Then $0 = \operatorname{tr}(A) = 7 + r\sqrt{5}$ for some $r \in \mathbb{Z}$, yielding $49 = 5r^2$ — impossible. Hence $R_3(K_{2,3}) \le 22$.
- **Structured negative checks (computational only):**
  - The $K_{19}$ witness has **no one-vertex extension**: the graph of pairs with codegree $\le 1$ in each color has clique number $3$, so at most $3+3+3 = 9 < 19$ edges can be attached to a new vertex $\infty$.
  - Exhaustive check of undirected cyclic colorings on $\mathbb{Z}_n$: unique (up to $3! = 6$ color permutations) at $n = 19$ (`(0,1,1,2,1,2,0,0,2)` on distances $1\dots 9$); **none** among all $3^{10} = 59049$ assignments for $n = 20$ or $n = 21$.
  - Anchor-degree symmetry reduction for $K_{20}$ (total wedge slack $120 \implies$ some vertex has excess $\le 6$, leaving 6 sorted degree triples) and $K_{21}$ (slack $63 \implies 3$ triples).

### 2.2 Reader Submissions by Reid Ryo Kawane (December 2026) — **Settling $R_3(K_{2,3}) = 20$**

| Submission | Date | Verdict | Zenodo DOI | Key Content & Audit Status |
| :--- | :--- | :--- | :--- | :--- |
| `pet579` | 2026-12-05 | `UNVERIFIED` | `10.5281/zenodo.24854619` (note: `24856199`) | Claimed $R_3(K_{2,3}) = 20$ via proving the single-color extremal number $\operatorname{ex}(20, K_{2,3}) = 63$, so 3 color classes hold $\le 3 \times 63 = 189 < 190 = \binom{20}{2}$ edges. Unverified because SAT CNFs/DRAT proofs and Farkas LP matrices were not yet published. |
| `jhjmvz` | 2026-12-05 (rev. 12-07) | `PARTIAL` | `10.5281/zenodo.24864930` | Published all 495 ASCII DIMACS `.cnf` + `.drat` proofs (15,567,949 lines; 167.46 s single-core `drat-trim`) and 1,015 integer Farkas duals; proved equisatisfiability of pinned block lex-leader symmetry breaking (Codish–Miller–Prosser–Stuckey IJCAI 2013 Thm 1). Referee independently replayed all 495 SAT proofs under `drat-trim` and formally verified `cake_lpr` and rebuilt the degree-sequence case split, leaving only the LP inequality matrices unchecked. |
| `ddv32j` | 2026-12-07 (rev. 12-08 / v3 12-09) | **`VERIFIED`** (2026-12-11) | `10.5281/zenodo.24952477` (v3: `24994441`; Concept: `10.5281/zenodo.24856198`) | Published full exact integer LP matrices (`Aeq, beq, Aub, bub, u`, 5,909 equality rows, 5,909 neighborhood-degree sum rows, 7,449 threshold low-neighbor cuts, 905 box upper bounds) + analytical proof that all 147 Branch B $C_3 \cup C_4$ cases are empty prior to SAT (opposite vertices of $C_4 \subset N(v_0)$ share $v_0$ and the other two $C_4$ vertices $\implies K_{2,3}$). Referee independently rebuilt all 1,015 LP matrices from scratch, verified validity of every inequality type, checked all 1,015 integer Farkas duals + tamper controls. |

**Bottom line on `ddv32j`:**
- **Proved & independently replayed (not yet peer-reviewed or Lean-formalized):**
  $$\operatorname{ex}(20, K_{2,3}) = 63 \quad \Longrightarrow \quad R_3(K_{2,3}) = 20.$$
- **Key methodological lesson for our swarm:** Rather than attacking a coupled 3-color Ramsey SAT formula on $K_{20}$ (570 variables, 465,880 clauses), **decoupling to the single-color Turán extremal number** $\operatorname{ex}(n, K_{s,t})$ succeeds whenever $k \cdot \operatorname{ex}(n, K_{s,t}) < \binom{n}{2}$! For $n = 20$, proving $\operatorname{ex}(20, K_{2,3}) \le 63$ reduced the problem to 10,354 degree sequences $\to$ 6,367 Layer-1 + 2,855 Layer-2 eliminations $\to$ 1,015 exact integer Farkas LP refutations $\to$ 117 SAT sequences (495 DRAT proofs, ~167 s total `drat-trim`).
- **Lean 4 gap:** Neither $20 \le R_3(K_{2,3}) \le 22$ nor $R_3(K_{2,3}) = 20$ has been formalized in Lean 4.

---

## 3. Published Mathematical Literature Survey

### 3.1 Exact Closed-Form Infinite Families
1. **Single color ($k = 1$):** For all $s, t \ge 1$,
   $$R_1(K_{s,t}) = s + t.$$
   (Trivial: $K_{s+t}$ itself contains $K_{s,t}$, while $K_{s+t-1}$ has too few vertices.)
2. **Trivial edge ($s = t = 1$, $K_{1,1} = K_2$):** For all $k \ge 1$, $R_k(K_{1,1}) = 2$.
3. **Multicolor Stars ($s = 1$ or $t = 1$) — Burr & Roberts (1973)** (`[BuRo1]`, extending Harary 1972 `[Har1]` for $k=2$):
   For all positive integers $k, t \ge 1$,
   $$R_k(K_{1,t}) = \begin{cases} k(t - 1) + 1 & \text{if } k \text{ and } t \text{ are both even}, \\ k(t - 1) + 2 & \text{otherwise.} \end{cases}$$
   *Proof sketch (ideal for Lean 4):*
   - *Upper bound:* At $m = k(t-1)+2$, each vertex has degree $k(t-1)+1$, so by pigeonhole some color has degree $\ge t$, giving $K_{1,t}$. When $k$ and $t$ are both even, at $m = k(t-1)+1$ (odd!), avoiding $K_{1,t}$ forces every vertex to have degree $\le t-1$ in every color, hence *exact* degree $t-1$ (odd!) in every color — contradicting the Handshaking Lemma ($m(t-1)$ is odd).
   - *Lower bound:* Construct a $k$-coloring of $K_{m-1}$ where every color has max degree $\le t-1$. When $m - 1 = k(t-1)+1$ is even ($k$ odd, $t$ even), use a $1$-factorization of $K_{m-1}$ grouped into $k$ edge-disjoint $(t-1)$-factors. When $t$ is odd ($t - 1 = 2r$ even), use a Hamiltonian/2-factor decomposition (or circulant difference partition on $\mathbb{Z}_{2kr+1}$ into $k$ symmetric sets of size $2r$). When $k, t$ are both even, $m - 1 = k(t-1)$ is even; take a $1$-factorization of $K_{k(t-1)}$ ($k(t-1)-1$ 1-factors) and assign at most $t-1$ 1-factors to each color.
   *(More generally, Burr–Roberts solved $R(K_{1,t_1}, \dots, K_{1,t_k}) = \Sigma + \varepsilon$ where $\Sigma = \sum_{i=1}^k (t_i - 1)$, with $\varepsilon = 1$ iff $\Sigma$ is even and at least one $t_i$ is even, and $\varepsilon = 2$ otherwise.)*
4. **Two-color $K_{2,t}$ structural characterization — Exoo, Harborth, & Mengersen (1989)** (`[EHM2]`):
   $$R_2(K_{2,t}) \le 4t - 2 \quad (\forall t \ge 2),$$
   with equality **if and only if** there exists a strongly regular $(4t - 3, 2t - 2, t - 2, t - 1)$-graph (a conference graph, e.g., Paley graph whenever $4t - 3$ is a prime power $\equiv 1 \pmod 4$!). Lortz & Mengersen (2002) `[LoM1]` conjecture $4t - 3 \le R_2(K_{2,t}) \le 4t - 2$ for all $t \ge 2$ (verified for all $t \le 16$).
   Also note the off-diagonal exact formula $R(K_{1,3}, K_{s,t}) = s + t + 2$ for all $s, t \ge 1$ (`[HaMe3]`).

### 3.2 General Upper Bounds
1. **Turán / Zarankiewicz Decoupling:** For every graph $H$ and $k \ge 1$, if $R_k(H) > n$ then $E(K_n)$ partitions into $k$ $H$-free graphs, so necessarily
   $$\binom{n}{2} \le k \cdot \operatorname{ex}(n, H).$$
2. **Kővári–Sós–Turán (1954) Double-Counting:** For any $K_{s,t}$-free graph $G$ on $n$ vertices,
   $$\sum_{v \in V} \binom{d(v)}{s} \le (t - 1)\binom{n}{s}, \qquad \operatorname{ex}(n, K_{s,t}) \le \frac{1}{2}(t-1)^{1/s} n^{2 - 1/s} + \frac{s-1}{2} n.$$
   Summing over $k$ colors in a $K_{s,t}$-free $k$-coloring of $K_n$ gives the exact non-asymptotic finite inequality (with $n - 1 = kq + r$, $0 \le r < k$):
   $$n \left(r\binom{q+1}{s} + (k - r)\binom{q}{s}\right) \le k(t - 1)\binom{n}{s}.$$
3. **Chung & Graham (1975)** (`[ChGra1]`):
   - General bound for $2 \le s \le t$:
     $$R_k(K_{s,t}) \le (t - 1)(k + k^{1/s})^s \quad \text{(in particular } R_k(K_{s,t}) \le (t-1 + o(1)) k^s \text{)}.$$
   - Sharp elementary $s = 2$ bound (all $k \ge 1, t \ge 2$):
     $$R_k(K_{2,t}) \le (t - 1)k^2 + k + 2.$$
4. **Universal Spectral Equality Obstruction for $s = 2$ (Bose–Shrikhande / Friendship-type):**
   In the KST inequality for $K_{2,t}$ at $n = (t-1)k^2 + k + 1$, we have $n - 1 = k d$ with $d = (t-1)k + 1$, and both sides match with **exact equality** ($k \binom{d}{2} = \frac{1}{2}k(t-1)(n-1)$). Equality forces every color class to be a $d$-regular graph in which every distinct pair has exact codegree $\lambda = t - 1$, so its adjacency matrix satisfies
   $$A^2 = m I + \lambda J, \qquad m := d - \lambda = (t-1)(k-1) + 1.$$
   On $1^\perp$ every eigenvalue is $\pm\sqrt{m}$, so $0 = \operatorname{tr}(A) = d + r\sqrt{m}$ ($r \in \mathbb{Z}$) requires **$m$ to be a perfect square $u^2$ with $u \mid d$ and $n - 1 \equiv d/u \pmod 2$**. Whenever this fails, we immediately get the sharper general bound:
   $$R_k(K_{2,t}) \le (t - 1)k^2 + k + 1.$$
   - For $t = 2$ ($C_4$), $m = k$ and $d = k + 1$: since $\gcd(k, k+1) = 1$, $u \mid d$ forces $u = 1 \implies k = 1$. Thus for **every $k \ge 2$**, $R_k(C_4) \le k^2 + k + 1$ (recovering Irving 1974 `[Ir]` and Chung 1974 `[Chu2]` in 4 lines of spectral algebra!).
   - For small $(k, t)$, this immediately proves $R_3(K_{2,3}) \le 22$ ($m=5$), $R_3(K_{2,4}) \le 31$ ($m=7$), $R_4(K_{2,3}) \le 37$ ($m=7$), and $R_3(K_{2,5}) \le 40$ ($m=9=3^2$, $3 \nmid 13$)!
5. **Recent Tighter Upper Bounds for $C_4$ ($K_{2,2}$):**
   - **Boza (2024)** (`[Boza8]`, arXiv:2409.12770): $R_k(C_4) \le k^2 + k$ for all even $k \ge 2$ (and specifically $R_6(C_4) \le 38$).
   - **Li & Lin (2025)** (`[LiLin1]`, *Acta Math. Appl. Sin. Engl. Ser.* 41(1), 286–294):
     $$R_k(C_4) \le k^2 + k - 1 \quad \text{for all even } k \ge 6.$$
6. **Sharpened $K_{3,3}$ Upper Bound:** Füredi (1996) proved $\operatorname{ex}(n, K_{3,3}) \le \frac{1}{2} n^{5/3} + n^{4/3} + 3n$, improving KST's leading constant from $2^{1/3}/2$ to $1/2$ and immediately implying $R_k(K_{3,3}) \le (1 + o(1)) k^3$.
7. **Asymptotics for Fixed $k, s$ and Large $t$:** Li–Tang–Zang (2005) `[LiTZ]`, Sun–Li (2006) `[SunLi]`, Dong–Li (2010) `[DoLi]`, and Liu–Du (cited in DS1.18 §3.3.2(k)) study $R_k(K_{s,t})$ as $t \to \infty$ (e.g., $R_2(K_{s,t}) = (2^s + o(1)) t$ for fixed $s$ and large $t$).

### 3.3 General Lower Bounds & Asymptotics
1. **Probabilistic Lower Bound (Chung–Graham 1975 `[ChGra1]`):** First-moment random $k$-coloring gives
   $$R_k(K_{s,t}) \ge (2\pi\sqrt{st})^{\frac{1}{s+t}} \left(\frac{s+t}{e^2}\right) k^{\frac{st-1}{s+t}}.$$
   The Lovász Local Lemma improves the exponent to $\frac{st-1}{s+t-2}$, which is still strictly smaller than $\min(s, t)$ for all $2 \le s \le t$ (e.g. $k^{3/2}$ vs $k^2$ for $K_{2,2}$; $k^2$ vs $k^3$ for $K_{3,3}$).
2. **Quadratic Lower Bounds for $K_{2,2} = C_4$:**
   - **Chung & Graham (1975)** (`[ChGra1]`): $R_k(C_4) \ge k^2 - k + 2$ whenever $k - 1$ is a prime power, establishing the exact asymptotic
     $$R_k(K_{2,2}) = (1 + o(1)) k^2.$$
   - **Lazebnik & Woldar (2000)** (`[LaWo1]`, JCTB 79, 172–176): $R_q(C_4) \ge q^2 + 2$ for odd prime powers $q$.
   - **Lazebnik & Mubayi (2002)** (`[LaMu]`, Adv. Appl. Math. 28, 544–559) and **Ling (2003)** (`[Ling]`, Ars Combin. 67, 221–229): Extended **$R_q(C_4) \ge q^2 + 2$ to ALL prime powers $q$**.
     *Explicit 3-line construction (verified and Lean-ready):* Take $V = (\mathbb{F}_q \times \mathbb{F}_q) \cup \{\infty\}$ ($|V| = q^2 + 1$) and color edges into $\mathbb{F}_q$ by
     $$c((a,b),(c,d)) = ac + b + d, \qquad c(\infty, (a,b)) = a.$$
     Every pair of distinct vertices has at most $1$ common neighbor in each color $\alpha \in \mathbb{F}_q$.
3. **Quadratic Lower Bounds for $K_{2,t+1}$ — Lazebnik & Mubayi (2002)** (`[LaMu]`):
   Whenever $k = p^a$ and $t = p^b$ are **powers of the same prime $p$**,
   $$t k^2 + 1 \le R_k(K_{2,t+1}) \le t k^2 + k + 2.$$
   *Explicit 3-line construction (verified and Lean-ready):* Take $V = \mathbb{F}_{p^{a+b}} \times \mathbb{F}_p^a$ ($|V| = p^{2a+b} = t k^2$), pick any $\mathbb{F}_p$-linear surjection $\pi : \mathbb{F}_{p^{a+b}} \to \mathbb{F}_p^a$ (kernel size $p^b = t$), and color edges into $\mathbb{F}_p^a$ by
   $$c((x,y),(x',y')) = \pi(x x') + y + y'.$$
   For $x = x', y \ne y'$ there are $0$ common neighbors; for $x \ne x'$ any common neighbor $(u,v)$ satisfies $\pi((x - x')u) = y' - y$, which has $|\ker \pi| = t$ solutions $u$ and each uniquely determines $v$, so every pair has $\le t$ common neighbors.
   *(Note: arXiv:2411.14364 by V. Taranchuk independently rediscovered this exact theorem and was subsequently withdrawn because `[LaMu]` had already proved it. See also Ling 2003 `[Ling]` for difference-packing lower bounds on $R_k(K_{2,t})$.)*
4. **Projective Norm-Graphs for $K_{3,3}$ and $K_{s,t}$ ($s \ge (t-1)!+1$) — Alon, Rónyai, & Szabó (1999)** (`[AlRóS]`, JCTB 76, 280–290):
   - **Theorem 3 (completely elementary algebra!):** Using the projective norm-graph $H(q,3)$ on $V = \mathbb{F}_{q^2}^* \times \mathbb{F}_q^*$ with edge coloring $c((A,a),(B,b)) = N(A+B)/(ab) \in \mathbb{F}_q^*$ (for $A \ne -B$, where $N(X) = X^{q+1}$), every color class is $K_{3,3}$-free (proved via a 4-line quadratic reduction, Lemma 2). The uncolored edges ($A = -B$) form $(q^2-1)/2$ vertex-disjoint copies of $K_{q-1,q-1}$, which can be colored simultaneously using $(1+o(1))(2q)^{1/3}$ extra colors recursively. Combined with Füredi's upper bound and prime gaps, this settles Chung–Graham's question:
     $$R_k(K_{3,3}) = (1 + o(1)) k^3.$$
   - **Theorem 8 (using Kollár–Rónyai–Szabó 1996 Lemma 4):** Generalizing to $H(q,t)$ on $\mathbb{F}_{q^{t-1}}^* \times \mathbb{F}_q^*$ gives, for every fixed $t \ge 2$ and $s \ge (t-1)! + 1$:
     $$R_k(K_{s,t}) = \Theta(k^t).$$

---

## 4. Tables of Exact Small Values & Tightest Known Bounds (2026)

### Table 1: Two-Color Complete Bipartite Ramsey Numbers $R_2(K_{s,t})$
*Source: Radziszowski Dynamic Survey DS1.18 (April 24, 2026), §3.3.1 Tables IVb, IVc & items (h)–(k).*

| $(s, t)$ | $R_2(K_{s,t})$ | Status & Primary Citation |
| :--- | :---: | :--- |
| $(1, t)$ | $2t - 1$ ($t$ even), $2t$ ($t$ odd) | Exact `[Har1, BuRo1]` |
| $(2, 2)$ | **6** | Exact `[ChH1]` |
| $(2, 3)$ | **10** | Exact `[Bu4]` |
| $(2, 4)$ | **14** | Exact `[EHM2]` |
| $(2, 5)$ | **18** | Exact `[EHM2]` |
| $(2, 6)$ | **21** | Exact `[EHM2]` |
| $(2, 7)$ | **26** | Exact `[EHM2]` |
| $(2, 8)$ | **30** | Exact `[EHM2]` |
| $(2, 9)$ | **33** | Exact `[EHM2]` |
| $(2, 10)$ | **38** | Exact `[EHM2]` |
| $(2, 11)$ | **42** | Exact `[EHM2]` |
| $(2, 12)$ | **46** | Exact `[EHM2]` |
| $(2, 13)$ | **50** | Exact `[EHM2]` |
| $(2, 14)$ | **54** | Exact `[EHM2]` |
| $(2, 15)$ | **57** | Exact `[EHM2]` |
| $(2, 16)$ | **62** | Exact `[EHM2]` |
| $(2, 17)$ | **65 – 66** | **OPEN** (first open $R_2(K_{2,t})$; $= 66 \iff \exists\ \text{srg}(65,32,15,16)$) `[EHM2]` |
| $(3, 3)$ | **18** | Exact `[HaMe3]` (Harborth–Mengersen 1991) |
| $(3, 4)$ | **25** | Exact `[VO, GoeVO, LidP]` (Van Overberghe 2020 / Goedgebeur–VO 2022 / Lidický–Pfender 2021) |
| $(3, 5)$ | **33** | Exact `[VO, LidP]` |
| $(3, 6)$ | $\ge 38$ | **OPEN** (`[HaKr2]` distance coloring; KST $\le 46$) |
| $(4, 4)$ | **33 – 49** | **OPEN** (`[VO]` lower, `[LidP]` flag-algebra SDP upper; KST $\le 58$) |
| $(4, 5)$ | $\ge 42$ | **OPEN** (`[HaKr2]`) |
| $(5, 5)$ | $\ge 54$ | **OPEN** (`[HaKr2]`) |

### Table 2: Multicolor 4-Cycle Ramsey Numbers $R_k(K_{2,2}) = R_k(C_4)$
*Source: Radziszowski DS1.18 §6.3.1–6.3.2 (pp. 61–63) & Li–Lin (2025).*

| $k$ | Known Value / Bounds | General Formula Bounds | Citations & Notes |
| :---: | :---: | :---: | :--- |
| $1$ | **4** | $4$ | Trivial |
| $2$ | **6** | $[6, 7]$ | Exact `[ChH1]` |
| $3$ | **11** | $[11, 13]$ | Exact `[BiaS]` (1,000 critical colorings of $K_{10}$ `[Ra4]`) |
| $4$ | **18** | $[18, 20]$ | Exact `[Ex2]` (lower), `[SunYLZ1]` (upper, 2007) |
| $5$ | **27 – 29** | $[27, 31]$ | **OPEN** (`[LaWo1]` lower $5^2+2=27$; upper $29$ via $\operatorname{ex}(29,C_4)$) |
| $6$ | **34 – 38** | $[27, 41]$ | **OPEN** (`[Ex22]` lower $34$; `[Boza8]` upper $38$; Li–Lin 2025 gives $41$) |
| $7$ | **51 – 57** | $[51, 57]$ | **OPEN** (`[LaWo1]` lower $7^2+2=51$; `[Ir, Chu2]` upper $7^2+7+1=57$) |
| $8$ | **66 – 71** | $[66, 71]$ | **OPEN** (`[Ling, LaMu]` lower $8^2+2=66$; `[LiLin1]` upper $8^2+8-1=71$) |

### Table 3: Multicolor $K_{2,3}$ Ramsey Numbers $R_k(K_{2,3})$

| $k$ | Known Value / Bounds | Status & Provenance |
| :---: | :---: | :--- |
| $1$ | **5** | Exact (trivial) |
| $2$ | **10** | Exact `[Bu4]` |
| $3$ | **20** *(verified Dec 2026)* | **Verified** on `erdosproblemaday.com/submission/ddv32j` (Kawane, Dec 2026: $K_{19}$ cubic-residue coloring + $\operatorname{ex}(20,K_{2,3})=63$ via 1,015 integer Farkas LPs & 495 DRAT/`cake_lpr` proofs; not yet in DS1.18 or Lean 4). Prior report `/report/558` gave $20 \le R_3(K_{2,3}) \le 22$. |
| $4$ | **33 – 37** | **OPEN!** Lower: $2 \cdot 4^2 + 1 = 33$ (`[LaMu]`, since $t=2, k=4$ are powers of $2$). Upper: $37$ via wedge-counting + spectral trace obstruction at $n=37$ ($A^2 = 7I + 2J \implies 81 = 7r^2$ impossible; beats Chung–Graham's $38$). Not listed in DS1.18! |
| $5$ | **$\le 56$** | **OPEN** (spectral drop from Chung–Graham $57$: $d=11, m=9=3^2, 3 \nmid 11$; no same-prime `[LaMu]` lower bound since $t=2, k=5$). |

### Table 4: Multicolor $K_{2,4}$, $K_{2,5}$, and $K_{3,3}$ Ramsey Numbers

| Parameters | Known Value / Bounds | Status & Provenance |
| :--- | :---: | :--- |
| $R_3(K_{2,4})$ | **28 – 31** | **OPEN (gap of 3!)** Lower: $3 \cdot 3^2 + 1 = 28$ (`[LaMu]`, $\mathbb{F}_9 \times \mathbb{F}_3$ construction, since $t=3, k=3$ are powers of $3$). Upper: $31$ via wedge-counting + spectral obstruction at $n=31$ ($A^2 = 7I + 3J \implies 100 = 7r^2$ impossible; beats Chung–Graham's $32$). Not listed in DS1.18! |
| $R_4(K_{2,4})$ | **$\le 53$** | **OPEN** (spectral drop from $54$: $m=10$ not a square; $t=3, k=4$ not same prime). |
| $R_3(K_{2,5})$ | **$\le 40$** | **OPEN** (spectral drop from $41$: $d=13, m=9=3^2, 3 \nmid 13$; no published lower bound). |
| $R_4(K_{2,5})$ | **65 – 69** | **OPEN (gap of 4!)** Lower: $4 \cdot 4^2 + 1 = 65$ (`[LaMu]`, $t=4, k=4$ powers of $2$). Upper: $69$ via spectral drop from $70$ ($m = 13$ not a square). |
| $R_3(K_{3,3})$ | **$18 < R_3(K_{3,3}) \le 63$** | **OPEN** (KST upper bound $63$; ARS99 gives $(1+o(1))k^3$ asymptotically, but for $k=3$ no sharp finite lower bound is cataloged in DS1.18). |

---

## 5. Why the General Problem is Open & Best Actionable Frontier Targets

### 5.1 Structural Obstructions to a Full Solution of Erdős #558
1. **The Zarankiewicz / Bipartite Turán Bottleneck:** Determining even the *order of magnitude* of $R_k(K_{s,t})$ for general $s, t$ is at least as hard as the famous open Zarankiewicz problem for $\operatorname{ex}(n, K_{s,t})$. Even for $K_{4,4}$ (and $K_{4,5}, K_{4,6}, K_{5,5}$), the true asymptotic exponent of $\operatorname{ex}(n, K_{4,4})$ is unknown (conjectured $\Theta(n^{7/4})$, best lower bound only probabilistic $\Omega(n^{8/5})$). Consequently, even the exponent of $k$ in $R_k(K_{4,4})$ is wide open (probabilistic $\Omega(k^{5/2})$ vs. KST $O(k^4)$).
2. **The Edge-Tiling Obstruction:** Even when $\operatorname{ex}(n, K_{s,t})$ is known asymptotically or exactly, $k \cdot \operatorname{ex}(n, K_{s,t}) \ge \binom{n}{2}$ is only necessary, not sufficient: a matching lower bound on $R_k(K_{s,t})$ requires partitioning $E(K_n)$ into $k$ edge-disjoint $K_{s,t}$-free graphs. Algebraic constructions (Lazebnik–Woldar, Lazebnik–Mubayi, Alon–Rónyai–Szabó) achieve this only along specific prime-power or norm-graph regimes.
3. **Hard Combinatorial Designs Even at $k = 2$:** Already for $k = 2, s = 2$, $R_2(K_{2,t}) = 4t - 2$ is equivalent to the existence of a conference graph $\text{srg}(4t-3, 2t-2, t-2, t-1)$, which is famously open starting at $4t - 3 = 65$ ($t = 17$).

### 5.2 Top Ranked Targets for Our Swarm (Lean 4 Formalization + Frontier Progress)

#### Track A — Genuine Infinite-Family & General Theorems (100% Formalizable in Lean 4, Zero `sorry`)
1. **Exact Infinite Families:**
   - $R_1(K_{s,t}) = s + t$ and $R_k(K_{1,1}) = 2$.
   - **Burr–Roberts (1973)** exact theorem for **all** $k, t \ge 1$: $R_k(K_{1,t}) = k(t-1)+1$ (both even) else $k(t-1)+2$.
2. **General Upper Bounds:**
   - Turán reduction + **Kővári–Sós–Turán / Chung–Graham** double-counting bound for all $k, s, t$, plus the sharp $s = 2$ bound $R_k(K_{2,t}) \le (t-1)k^2 + k + 2$.
   - **Spectral trace obstruction** at $n = (t-1)k^2 + k + 1$: yields $R_k(K_{2,2}) \le k^2 + k + 1$ ($\forall k \ge 2$) AND simultaneously gives $R_3(K_{2,3}) \le 22$, $R_3(K_{2,4}) \le 31$, $R_4(K_{2,3}) \le 37$, $R_3(K_{2,5}) \le 40$ from one unified Lean theorem!
3. **Algebraic Infinite-Family Lower Bounds (all 3-line proofs!):**
   - **Lazebnik–Woldar / Ling:** $R_q(K_{2,2}) \ge q^2 + 2$ for every prime power $q$ (via $\mathbb{F}_q^2 \cup \{\infty\}$, $c((a,b),(c,d)) = ac+b+d$, $c(\infty,(a,b)) = a$) $\implies$ asymptotic $R_k(K_{2,2}) = (1+o(1))k^2$ (or explicit prime-power / Bertrand bounds).
   - **Lazebnik–Mubayi (2002):** $R_k(K_{2,t+1}) \ge t k^2 + 1$ for $k = p^a, t = p^b$ (via $\mathbb{F}_{p^{a+b}} \times \mathbb{F}_p^a$, $c((x,y),(x',y')) = \pi(xx') + y + y'$).
   - *(Stretch)* **Alon–Rónyai–Szabó (1999) Lemma 2 & Theorem 1:** $K_{3,3}$-freeness of the projective norm-graph coloring on $\mathbb{F}_{q^2}^* \times \mathbb{F}_q^*$ (elementary quadratic proof!).

#### Track B — Ranked Open Research-Frontier Exact Values / Bound Improvements
1. **#1 Best New Frontier Target: $R_3(K_{2,4}) \in [28, 31]$ (gap of ONLY 3!)**
   - *Why it's extraordinary:* Not cataloged in DS1.18 or anywhere on `erdosproblemaday.com`! We already have a 3-line algebraic lower bound $28$ ($\mathbb{F}_9 \times \mathbb{F}_3$) and a 4-line spectral upper bound $31$ ($A^2 = 7I + 3J$).
   - *Attack:*
     - **Lower bound:** Search cyclic/Cayley/SA/SAT 3-colorings of $K_{28}, K_{29}, K_{30}$ avoiding $K_{2,4}$. Any hit immediately improves the lower bound and is trivially checkable in Lean 4 via `decide`!
     - **Upper bound:** Check Turán decoupling! For $n = 30$, $\binom{30}{2} = 435 = 3 \times 145$, so proving $\operatorname{ex}(30, K_{2,4}) \le 144$ (average degree $< 9.6$, whereas KST gives $\le 147$) would immediately prove $R_3(K_{2,4}) \le 30$! Even checking $n = 28$ ($\binom{28}{2} = 378 = 3 \times 126$) or $n = 29$ ($\binom{29}{2} = 406 \implies 136$ edges) via degree-sequence + Farkas LP + SAT (the Kawane blueprint!) could completely **settle the exact value of $R_3(K_{2,4})$**!
2. **#2 Best New Frontier Target: $R_4(K_{2,3}) \in [33, 37]$ (gap of ONLY 4!)**
   - *Why it's compelling:* Not in DS1.18! Already boxed to $[33, 37]$ by Lazebnik–Mubayi ($\mathbb{F}_8 \times \mathbb{F}_4$) and our spectral obstruction at $n = 37$ ($A^2 = 7I + 2J$).
   - *Attack:* Search cyclic/Cayley/SAT 4-colorings on $K_{33}\dots K_{36}$ (e.g., quartic residues mod $37$? No, $37$ is ruled out, check $33$–$36$!), and check whether $\operatorname{ex}(36, K_{2,3}) < \binom{36}{2}/4 = 157.5$ (so $\le 157$)!
3. **#3 Lean-Certification Frontier Target: $R_3(K_{2,3}) \in [20, 22]$ (and optionally $= 20$)**
   - Directly formalizing the $K_{19}$ cubic-residue witness ($R_3(K_{2,3}) \ge 20$) and the spectral upper bound ($R_3(K_{2,3}) \le 22$) in Lean 4 is fast, clean, and gives the first machine-checked formalization of the Wave 6b theorem! (Full Lean 4 certification of Kawane's $\operatorname{ex}(20, K_{2,3}) = 63$ is also feasible via Lean's `bv_decide`/LRAT or Farkas checker if desired, though 495 DRAT proofs + 1,015 Farkas LPs is heavy engineering.)
4. **#4 Classic Hard Frontier Targets:**
   - **$R_5(C_4) \in [27, 29]$** (open since 2000; only $n = 27, 28$ open; notorious computational challenge, though finding a $K_{27}$ 5-coloring would be a landmark improvement!).
   - **$R_3(K_{2,5}) \le 40$** and **$R_3(K_{3,3}) \le 63$**: establishing the first strong explicit lower bounds (via cyclotomic/circulant/SAT constructions) and verifying them in Lean 4!
   - **$R_2(K_{4,4}) \in [33, 49]$** and **$R_6(C_4) \in [34, 38]$**: two-color / 6-color frontier gaps where explicit coloring search can push lower bounds.

---

## 6. Key References

- `[Er81c]` P. Erdős, *Some new problems and results in graph theory and other branches of combinatorial mathematics*, LNM 885 (1981), 9–17.
- `[BuRo1]` S. A. Burr & J. A. Roberts, *On Ramsey numbers for stars*, Utilitas Math. 4 (1973), 217–220.
- `[Ir]` R. W. Irving, *Generalised Ramsey numbers for small graphs*, Discrete Math. 9 (1974), 251–264.
- `[Chu2]` F. R. K. Chung, *On triangular and cyclic Ramsey numbers with $k$ colors*, Springer LNM 406 (1974), 236–241.
- `[ChGra1]` F. R. K. Chung & R. L. Graham, *On multicolor Ramsey numbers for complete bipartite graphs*, J. Combin. Theory Ser. B 18 (1975), 164–169.
- `[EHM2]` G. Exoo, H. Harborth, & I. Mengersen, *On Ramsey number of $K_{2,n}$*, Graph Theory, Combinatorics, Algorithms, and Applications (SIAM, 1989), 207–211.
- `[HaMe3]` H. Harborth & I. Mengersen, *The Ramsey number of $K_{3,3}$*, Combinatorics, Graph Theory, and Applications Vol. 2 (Wiley, 1991), 639–644.
- `[AlRóS]` N. Alon, L. Rónyai, & T. Szabó, *Norm-graphs: variations and applications*, J. Combin. Theory Ser. B 76 (1999), 280–290.
- `[LaWo1]` F. Lazebnik & A. Woldar, *New lower bounds on the multicolor Ramsey numbers $r_k(C_4)$*, J. Combin. Theory Ser. B 79 (2000), 172–176.
- `[AxFM]` M. Axenovich, Z. Füredi, & D. Mubayi, *On generalized Ramsey theory: the bipartite case*, J. Combin. Theory Ser. B 79 (2000), 66–86.
- `[LaMu]` F. Lazebnik & D. Mubayi, *New lower bounds for Ramsey numbers of graphs and hypergraphs*, Adv. Appl. Math. 28 (2002), 544–559.
- `[LoM1]` R. Lortz & I. Mengersen, *On the Ramsey numbers $r(K_{2,n-1}, K_{2,n})$ and $r(K_{2,n}, K_{2,n})$*, Utilitas Math. 61 (2002), 87–95.
- `[Ling]` A. C. H. Ling, *Some applications of combinatorial designs to extremal graph theory*, Ars Combin. 67 (2003), 221–229.
- `[SunYLZ1]` Y. Sun, Y. Yang, X. Lin, & W. Zheng, *The value of the Ramsey number $R_4(C_4)$*, Utilitas Math. 73 (2007), 33–44.
- `[LidP]` B. Lidický & F. Pfender, *Semidefinite programming and Ramsey numbers*, SIAM J. Discrete Math. 35(4) (2021).
- `[GoeVO]` J. Goedgebeur & S. Van Overberghe, *New bounds for Ramsey numbers $R(K_k-e, K_l-e)$*, Discrete Appl. Math. 307 (2022), 212–221.
- `[Boza8]` L. Boza, *Exact values and bounds for Ramsey numbers of $C_4$ versus a star graph*, arXiv:2409.12770 (2024).
- `[LiLin1]` T.-Y. Li & Q.-Z. Lin, *Upper bounds on the multicolor Ramsey numbers $r_k(C_4)$*, Acta Math. Appl. Sin. Engl. Ser. 41(1) (2025), 286–294.
- `[DS1.18]` S. P. Radziszowski, *Small Ramsey Numbers*, Electronic Journal of Combinatorics, Dynamic Survey DS1, Revision #18 (April 24, 2026).
- `[Kaw26]` R. R. Kawane, *Determination of $R_3(K_{2,3}) = 20$ via $\operatorname{ex}(20, K_{2,3}) = 63$*, Zenodo Concept DOI `10.5281/zenodo.24856198` (v3 `24994441`, Dec 2026); verified at `erdosproblemaday.com/submission/ddv32j`.
