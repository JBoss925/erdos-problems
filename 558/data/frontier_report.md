# Computational Frontier Report: Erdős Problem #558 ($R_k(K_{s,t})$)

> **Author:** `@frontier-searcher`  
> **Scope:** Independent computational lower-bound constructions, symmetric Generalized Hadamard (GH) discoveries, and Turán decoupling upper-bound investigations in `scripts/` and `data/`. Every witness below is 100% independently brute-force verified by `scripts/verify_all_data.py` (0 violations).

---

## 1. Main Breakthrough: Symmetric Generalized Hadamard Constructions Beyond Lazebnik–Mubayi

Lazebnik–Mubayi (2002) proved $R_k(K_{2, L+1}) \ge L k^2 + 1$ only when $k = p^a$ and $L = p^b$ are **powers of the same prime $p$**, leaving coprime regimes like $(k, L) \in \{(3, 4), (4, 3), (5, 2)\}$ without quadratic lower bounds in Radziszowski's Dynamic Survey (DS1.18).

### General Lemma (Formalizable in ~15 lines of Lean 4)
Let $(G, +)$ be any finite abelian group of order $k$, and let $F : \operatorname{Fin} m \to \operatorname{Fin} m \to G$ be a **symmetric** matrix ($F_{i,j} = F_{j,i}$) such that for every $i < j$ and every $d \in G$,
$$|\{u \in \operatorname{Fin} m : F_{i,u} - F_{j,u} = d\}| \le L.$$
Then the symmetric $k$-coloring $c((x, y), (x', y')) = F_{x,x'} + y + y' \in G$ on $V = \operatorname{Fin} m \times G$ ($|V| = km$) has **no monochromatic $K_{2, L+1}$**, proving
$$R_k(K_{2, L+1}) \ge km + 1.$$
*(Proof: Any common neighbor $(u, v)$ of $(x_1, y_1) \ne (x_2, y_2)$ in color $c$ satisfies $F_{x_1, u} - F_{x_2, u} = y_2 - y_1$ and uniquely determines $v = c - y_1 - F_{x_1, u}$. If $x_1 = x_2$ then $y_1 \ne y_2$, giving $0$ solutions; if $x_1 \ne x_2$ there are at most $L$ solutions $u$.)*

### Three New Verified Coprime-Regime Frontier Records (Uncataloged in DS1.18!)

| Ramsey Number | Prior Known Bounds | **New Bounds** | Gap | New Witness & Certificate Files |
| :--- | :---: | :---: | :---: | :--- |
| **$R_3(K_{2,5})$** | $\le 40$ *(no DS1.18 lower; $\mathbb{Z}_{31} \implies 32$)* | **$[37, 40]$** | **3** | Symmetric $\text{GH}(\mathbb{Z}_3, 4)$ of order $12 \to K_{36}$ (`data/GH_3_4_order12.txt`, `data/FOUND_R3_K25_K36_GH34.json`); `[210, 210, 210]` edges, max codegree $4$. *(Also progressive witnesses: $K_{32}$ via $\mathbb{Z}_2 \times \mathbb{Z}_{16}$, $K_{33}$ via $3 \times \mathbb{Z}_{11}$, $K_{34}$ via $2 \times \mathbb{Z}_{17}$.)* |
| **$R_4(K_{2,4})$** | $\le 53$ *(no DS1.18 lower; $\gcd(4,3)=1$)* | **$[49, 53]$** | **4** | Symmetric $\text{GH}(\mathbb{Z}_2 \times \mathbb{Z}_2, 3)$ of order $12 \to K_{48}$ (`data/FOUND_R4_K24_K48_GH_Z2xZ2_matrix.txt`, `data/FOUND_R4_K24_K48_GH_Z2xZ2.json`); `[282, 282, 282, 282]` edges, max codegree $3$. |
| **$R_5(K_{2,3})$** | $\le 56$ *(no DS1.18 lower; $\gcd(5,2)=1$)* | **$[51, 56]$** | **5** | Symmetric $\text{GH}(\mathbb{Z}_5, 2)$ of order $10 \to K_{50}$ (`data/FOUND_R5_K23_K50_GH_Z5_matrix.txt`, `data/FOUND_R5_K23_K50_GH_Z5.json`); `[245, 245, 245, 245, 245]` edges, max codegree $2$. |

With these three discoveries, **every single one of the 7 frontier upper bounds** proved in `Erdos558/SpectralUpperBounds.lean` now has a matching lower bound within 3–5 vertices:
- $R_3(K_{2,3}) \in [20, 22]$ (exact $= 20$ via Kawane 2026)
- $R_3(K_{2,4}) \in [28, 31]$
- $R_4(K_{2,3}) \in [33, 37]$
- $R_3(K_{2,5}) \in [37, 40]$ *(new!)*
- $R_4(K_{2,4}) \in [49, 53]$ *(new!)*
- $R_5(K_{2,3}) \in [51, 56]$ *(new!)*
- $R_4(K_{2,5}) \in [65, 69]$

---

## 2. Lower-Bound Search Results on Tight Same-Prime / Classic Gaps

Using custom freestanding `-O3 -march=native` C DLL engines (`scripts/ramsey_engine.c`, `scripts/orbit_engine.c`, `scripts/twisted_engine.c`) running on 24 cores (~140M moves/s):

1. **$R_3(K_{2,4}) \in [28, 31]$** ($n = 28, 29, 30$):
   - Exhaustive Cayley sweeps proved **zero** $K_{2,4}$-free 3-colorings exist on $\mathbb{Z}_{28}, \mathbb{Z}_2 \times \mathbb{Z}_{14}, D_{14}, \mathbb{Z}_{29}, \mathbb{Z}_{30}, D_{15}$.
   - Multi-block untwisted and twisted orbit sweeps ($2 \times \mathbb{Z}_{14}$, $4 \times \mathbb{Z}_7$, $3 \times \mathbb{Z}_9 + 1$, $3 \times \mathbb{Z}_3^2 + 1$, $9 \times \mathbb{Z}_3 + 1$, $7 \times \mathbb{Z}_4$, $10 \times \mathbb{Z}_3$) and seeded SA/Tabu from $\mathbb{F}_9 \times \mathbb{F}_3 + \infty$ ($E = 63$) reached a best near-miss of **$E = 56$** violations on $K_{28}$ (`4xZ_7`).
2. **$R_4(K_{2,3}) \in [33, 37]$** ($n = 33, 34, 35, 36$):
   - Exhaustive Cayley sweeps proved **zero** $K_{2,3}$-free 4-colorings exist on $\mathbb{Z}_{33}, \mathbb{Z}_{34}, D_{17}, \mathbb{Z}_{35}$.
   - Orbit search on $4 \times (\mathbb{Z}_2 \times \mathbb{Z}_4) + 1$ hit $E = 24$ (3 pair-orbits, half the $E = 48$ of $\mathbb{F}_8 \times \mathbb{F}_4 + \infty$), and Iterated Tabu relaxation reached a remarkable near-miss of only **$E = 16$** violations out of $2,112$ pairs on $K_{33}$.
3. **$R_5(C_4) \in [27, 29]$** ($n = 27, 28$):
   - Best 1-vertex extension of Lazebnik–Woldar $\mathbb{F}_5^2 \cup \{\infty\}$ ($K_{26}$) to $K_{27}$ hits **$E = 10$** violations (out of $1,755$ pairs), which remained a rigid local minimum under SA and Tabu.

---

## 3. Turán Decoupling Upper-Bound Investigation

Using `scripts/turan_probe.py` (24-core SA on fixed edge counts) and `scripts/turan_upper_analysis.py` (exact degree-sequence enumeration with KST + Erdős–Gallai + Layer-1 neighborhood-sum pruning $\sum_{u \in N(v)} (d(u)-1) \le (t-1)(n-1)$):

| Target Upper Bound | Decoupling Threshold | KST Max | Surviving Degree Sequences | SA Existence Probe | Verdict |
| :--- | :---: | :---: | :---: | :--- | :--- |
| $R_2(C_4) \le 6$ | $\text{ex}(6, C_4) \le 7$ ($e = 8$) | $8$ | **$3$** | Not found | **Proved in `SmallValues.lean`** |
| $R_2(K_{2,3}) \le 10$ | $\text{ex}(10, K_{2,3}) \le 22$ ($e = 23$) | $23$ | **$17$** | $\text{ex} = 22$ ($23$ not found, $22$ exists) | **Proved in `SmallValues.lean`** |
| $R_3(C_4) \le 11$ | $\text{ex}(11, C_4) \le 18$ ($e = 19$) | $20$ | **$42$** | $\text{ex} = 18$ ($19$ not found, $18$ exists) | **Proved in `SmallValues.lean`** |
| $R_5(C_4) \le 28$ | $\text{ex}(28, C_4) \le 75$ ($e = 76$) | $81$ | — | **76-edge $C_4$-free graph EXISTS!** | **Decoupling ruled out** ($5 \cdot 76 > 378$) |
| $R_4(K_{2,3}) \le 36$ | $\text{ex}(36, K_{2,3}) \le 157$ ($e = 158$) | $159$ | **$2,051$** | Not found ($E \ge 62$ at $e = 158$) | **Prime future Kawane-style LP/SAT target!** (5× fewer seqs than Kawane's 10,354 for $n=20$!) |
| $R_3(K_{2,4}) \le 30$ | $\text{ex}(30, K_{2,4}) \le 144$ ($e = 145$) | $147$ | **$15,681$** | Not found ($E \ge 36$ at $e = 145$) | **Viable future Kawane-style LP/SAT target!** |

---

## 4. Inventory of Verified Certificates in `data/`

- Small exact & baseline witnesses: `cert_R2_C4_K5.json`, `cert_R3_C4_K10.json`, `cert_R2_K23_K9.json`, `cert_R3_K23_K19.json`, `cert_R3_K24_K27_LM.json`, `cert_R4_K23_K32_LM.json`, `cert_R3_K25_K31.json`.
- Progressive $R_3(K_{2,5})$ records: `FOUND_R3_K25_Z_2xZ_16.json` ($K_{32}$), `FOUND_R3_K25_K33_3xZ_11.json` ($K_{33}$), `FOUND_R3_K25_K34_2xZ_17.json` ($K_{34}$), **`FOUND_R3_K25_K36_GH34.json` + `GH_3_4_order12.txt` ($K_{36} \implies R_3(K_{2,5}) \ge 37$)**.
- Coprime Symmetric GH records: **`FOUND_R4_K24_K48_GH_Z2xZ2.json` + `FOUND_R4_K24_K48_GH_Z2xZ2_matrix.txt` ($K_{48} \implies R_4(K_{2,4}) \ge 49$)** and **`FOUND_R5_K23_K50_GH_Z5.json` + `FOUND_R5_K23_K50_GH_Z5_matrix.txt` ($K_{50} \implies R_5(K_{2,3}) \ge 51$)**.
