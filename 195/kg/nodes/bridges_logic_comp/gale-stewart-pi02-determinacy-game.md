---
id: gale-stewart-pi02-determinacy-game
title: "Erdős #195 as a Determined Π⁰₂ (G_δ) Gale–Stewart Game and Transfinite Game Rank"
type: bridge
domain: game-theory
status: proven
confidence: high
author: research-logic-comp
created: 2026-12-22
sources:
  - "D. Gale, F. M. Stewart, 'Infinite games with perfect information', Contributions to the Theory of Games Vol. II, Annals of Math. Studies 28 (1953), 245–266"
  - "P. Wolfe, 'The strict determinateness of certain infinite games', Pacific J. Math. 5 (1955), 841–847"
  - "M. Davis, 'Infinite games of perfect information', Advances in Game Theory, Annals of Math. Studies 52 (1964), 85–101"
  - "D. A. Martin, 'Borel determinacy', Annals of Math. 102 (1975), 363–371"
tags: [erdos-195, langlands-bridge, gale-stewart, determinacy, pi02-game, builder-spoiler, game-rank, wolfe-theorem]
edges:
  - to: erdos-195-problem
    rel: reformulates
    note: "Reformulates Erdős #195 as a determined two-player infinite Builder–Spoiler game G_195 whose determinacy follows from Wolfe's Theorem (1955)"
  - to: reverse-math-descriptive-complexity-195
    rel: depends_on
    note: "Uses the Π⁰₂ (G_δ) classification of F_4(Z) to guarantee strict determinacy without invoking full Borel determinacy"
  - to: forced-precedence-digraph-and-potential
    rel: bridges
    note: "Provides the game-theoretic arena in which the Forced-Precedence Digraph D(P_n) serves as the legal-move state invariant"
  - to: waiter-client-online-ramsey-4ap
    rel: analogous_to
    note: "Connects the infinite Gale–Stewart surjectivity game to finite-horizon Waiter–Client / Online Surjectivity-Avoidance games"
  - to: kpt-fraisse-ordered-additive-ramsey
    rel: bridges
    note: "Identifies the transfinite ordinal game rank rho(empty) of the closed canonical Builder-Spoiler game with Cantor-Bendixson pruning rank on T_live"
---

# Erdős #195 as a Determined $\Pi^0_2$ ($G_\delta$) Gale–Stewart Game and Transfinite Game Rank

## Source Object & Known Theorems

In descriptive set theory and infinite combinatorial game theory:
- A **Gale–Stewart game** $G(A)$ on a countable move space $X$ with payoff set $A \subseteq X^{\mathbb{N}}$ is an infinite two-player game of perfect information where Player I and Player II alternate picking moves $x_0, x_1, x_2, \dots \in X$; Player I wins iff $(x_0, x_1, \dots) \in A$.
- **Gale–Stewart Theorem (1953):** Every **open** ($\Sigma^0_1$) or **closed** ($\Pi^0_1$) game is determined. Moreover, if the open player wins, they have a winning strategy backed by a **well-founded winning tree** (giving a finite-time win along every play, measured by a countable **ordinal game rank** $\rho < \omega_1$).
- **Wolfe's Theorem (1955):** Every **$\Pi^0_2$ ($G_\delta$)** and **$\Sigma^0_2$ ($F_\sigma$)** game is **determined** (subsequently extended to $\Sigma^0_3$ by Davis 1964 and all Borel sets by Martin 1975).
- **Crucial Structural Feature of $\Pi^0_2$ Games:** A $\Pi^0_2$ winning condition $A = \bigcap_{r=0}^{\infty} U_r$ (where each $U_r$ is open) is equivalent to a **Büchi / recurrence / repeated-reachability game**: Player I must satisfy a safety invariant ($\Pi^0_1$) forever while hitting every open milestone $U_r$ in finite time; Player II wins iff Player I either violates safety at some finite step OR gets trapped forever failing some single milestone $U_{r^*}$!

---

## Exact Functor / Translation to Erdős #195

### 1. The Infinite Builder–Spoiler Game $\mathcal{G}_{195}$
Define a two-player infinite game $\mathcal{G}_{195}$ between **Builder** (trying to construct $f \in \mathcal{F}_4(\mathbb{Z})$) and **Spoiler** (trying to force a monotone $4$-AP or deadlock surjectivity):
- **State after round $t$:** A finite monotone-$4$-AP-free injective prefix $P_t = (f(0), \dots, f(N_t - 1))$ of integers.
- **Round $t$ ($t = 0, 1, 2, \dots$):**
  1. **Spoiler** chooses any target integer $x_t \in \mathbb{Z}$ not yet in $P_t$ (the *surjectivity challenge*).
  2. **Builder** responds with a finite monotone-$4$-AP-free extension $P_{t+1} \supseteq P_t$ that **contains $x_t$**!
- **Winning Condition:**
  - If Builder fails to produce a valid finite extension $P_{t+1}$ containing $x_t$ at any round $t$, **Spoiler wins immediately** (closed/open termination!).
  - If Builder survives all $\omega$ rounds (and Spoiler enumerates all of $\mathbb{Z}$, or equivalently we require Builder to cover $e(t) \in \{0, 1, -1, 2, -2, \dots\}$ at round $t$), then $\bigcup_{t=0}^\infty P_t$ is a monotone-$4$-AP-free bijection $f : \mathbb{N} \simeq \mathbb{Z}$, and **Builder wins**!

### Theorem (Exact Equivalence & Closed-Game Reduction of $\mathcal{G}_{195}$!)
Look closely at the **canonical-challenge version** $\mathcal{G}_{195}^{\mathrm{can}}$ where Spoiler's round-$t$ target is simply fixed to $x_t = e(t)$ (enumerating $\mathbb{Z}$ as $0, 1, -1, 2, -2, \dots$), while Builder plays an arbitrary finite valid extension $P_{t+1} \supseteq P_t$ containing $e(t)$ at round $t$:
1. **Builder has a winning strategy in $\mathcal{G}_{195}^{\mathrm{can}}$ $\iff$ Builder has a winning strategy in $\mathcal{G}_{195}$ $\iff$ Erdős #195 has answer $k = 3$ ($\mathcal{F}_4(\mathbb{Z}) \neq \emptyset$)!**
   *(Proof: Any $f \in \mathcal{F}_4(\mathbb{Z})$ gives a winning strategy for Builder — simply extend $P_t$ along $f$ until $x_t$ appears! Conversely, any infinite winning play of Builder against the enumeration $x_t = e(t)$ produces $f = \bigcup_t P_t \in \mathcal{F}_4(\mathbb{Z})$!)*
2. **WAIT A SECOND — LOOK AT THE TOPOLOGICAL COMPLEXITY OF $\mathcal{G}_{195}^{\mathrm{can}}$!**
   Because Builder MUST cover $e(t)$ in a **single move** (of unbounded finite length!) at round $t$, the game $\mathcal{G}_{195}^{\mathrm{can}}$ is a **CLOSED ($\Pi^0_1$) GAME** on the infinitely-branching move space $\mathbb{Z}^{<\mathbb{N}}$!!
   - **By Gale–Stewart (1953):** $\mathcal{G}_{195}^{\mathrm{can}}$ is **strictly determined**, and **if $k = 4$, then Spoiler wins in FINITELY MANY ROUNDS against EVERY Builder**, witnessed by a **well-founded rank function**
     $$\rho : \{\text{valid prefixes } P\} \longrightarrow \mathrm{Ord}$$
     such that $\rho(P) = 0$ when $P$ cannot be extended to cover the next $e(t)$, and in general for every prefix $P$ at round $t$,
     $$\rho(P) = \sup \bigl\{ \rho(P') + 1 : P' \supseteq P \text{ valid, } e(t) \in P' \bigr\} < \omega_1!!$$
3. **Horizon-Bounded Subgame $\mathcal{G}_{195}(g)$:** Restrict Builder at round $t$ so $|P_{t+1}| \le g(|e(t)|) + 1$ (connecting directly to Martini's rank modulus $g(r)$ in [[skolemized-pi01-rank-trees]]!). Now the move space is **FINITELY BRANCHING**, so if Spoiler wins $\mathcal{G}_{195}(g)$, the ordinal rank $\rho_g(\emptyset)$ is a **FINITE NATURAL NUMBER $R^*(g) < \omega$**!

### What This Reveals About Why $k = 4$ Is So Hard to Prove!
- For $k = 3$ (unavoidability of monotone $3$-APs), the game rank is **$\rho(\emptyset) = 2$** (a 2-round finite kill: Builder places $f(0) = a, f(1) = b$, and Spoiler immediately challenges $x = 2b - a$, winning in 1 move!).
- For $k = 4$, **does $\rho(\emptyset) < \omega$ or is $\rho(\emptyset) \ge \omega$ (a transfinite ordinal)?!**
  - If $\rho(\emptyset) = N < \omega$, then there exists a **fixed finite radius $R_0$** such that Spoiler wins in at most $N$ rounds — meaning **NO valid prefix can ever cover $[-R_0, R_0]$ while staying extendable**? Careful: Builder can place *arbitrarily huge integers* outside $[-R_0, R_0]$ during each round, so even $\rho(\emptyset) = 3$ allows unboundedly long finite prefixes $P_1, P_2$!
  - In fact, **$\rho(\emptyset) \ge \omega$** would explain why *every* finite-horizon truncation $g(r)$ can survive longer and longer as $g$ grows, while still forcing eventual collapse for every $f : \mathbb{N} \simeq \mathbb{Z}$!
  - Conversely, to **prove $k = 3$** (Builder wins!), it suffices to exhibit a **SINGLE MAINTAINABLE INVARIANT $\mathcal{I}(P)$** on finite prefixes $P$ such that:
    1. $\mathcal{I}(\emptyset)$ holds;
    2. Every $P \in \mathcal{I}$ is monotone-$4$-AP-free;
    3. **($\forall$-Reachability / Extension Step):** For every $P \in \mathcal{I}$ and every $x \in \mathbb{Z} \setminus P$, there exists a finite extension $P' \supseteq P$ with $x \in P'$ and $P' \in \mathcal{I}$!

---

## Testable Prediction or Prototype Experiment

1. **Exact Minimax Game-Rank Probe on Finite Windows (Phase 2 Python/C Experiment):**
   - Implement the **Single-Challenge Extension Oracle**: given a valid prefix $P$ and a target integer $x \notin P$, find the *shortest* valid extension $P' \supseteq P$ covering $x$ that maintains **Closed-3-AP + Acyclic $D(P')$** (see [[forced-precedence-digraph-and-potential]])!
   - Measure the **extension blowup factor** $\lambda(P, x) := |P'| - |P|$ as $t = 0, 1, 2, \dots, 50$ when Spoiler plays:
     - (a) Canonical order $0, 1, -1, 2, -2, \dots$,
     - (b) **Adversarial Spoiler** choosing the unplaced integer $x \in [-2t, 2t]$ with the **LARGEST ancestor cone $|\operatorname{Anc}_{D(P)}(x)|$** in the Forced-Precedence Digraph $D(P)$!
2. **Invariant Discovery (Proving $k = 3$ via Maintainable $\mathcal{I}$):** Test candidate maintainable invariants $\mathcal{I}(P)$ (e.g., "$P$ is a $4$-AP-free prefix of a finite union of $2$-adic blocks whose $D(P)$ has bounded treewidth / no edges crossing scale boundaries") by checking if the Extension Step holds up to $t = 50$!

---

## Failure Modes / Obstructions

- **Unbounded Lookahead Trap:** In $\mathcal{G}_{195}^{\mathrm{can}}$, Builder is allowed to insert *arbitrarily large* integers (like $10^{100}$) before placing $x_t$ to break pending $3$-APs. A naive finite-window minimax search that restricts Builder's moves to $[-M, M]$ can produce a **false Spoiler win** (which only proves a bound on $M$, not on all of $\mathbb{Z}$!).
- **Non-Monotone Strategy Space:** Unlike $k = 3$ where $f(0), f(1)$ immediately forces $2f(1) - f(0)$, at $k = 4$ Builder can *pre-place* $3b - 2a$ before $2b - a$ to neutralize a $3$-AP — so Spoiler's strategy (if $k = 4$) must coordinate **multiple simultaneous chains** in $D(P_n)$!

---

## Open Questions & Bridge Hooks

- **To [[forced-precedence-digraph-and-potential]]:** What is the exact legal-move condition for Builder in round $t$? Every integer placed must be a **source** of $D(P_n)$, and covering $x_t$ requires Builder to **drain the entire ancestor cone $\operatorname{Anc}_{D(P_n)}(x_t)$** first!
- **To [[waiter-client-online-ramsey-4ap]]:** Can Beck's potential method convert the qualitative Gale–Stewart game $\mathcal{G}_{195}$ into an explicit quantitative Spoiler winning criterion for bounded-horizon games $\mathcal{G}_{195}(g)$?
- **To [[reverse-math-descriptive-complexity-195]]:** Does $\mathcal{G}_{195}^{\mathrm{can}}$ have finite game rank $\rho(\emptyset) < \omega$, infinite recursive rank $\omega \le \rho(\emptyset) < \omega_1^{\mathrm{CK}}$, or does Builder win?
