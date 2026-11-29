# The Dual Smale Mean Value Conjecture for Degree Ten ($n = 10$)

**Unconditional proof and strict uniqueness of the Dual Smale Mean Value Conjecture at degree $n = 10$ — the first degree where $P(\zeta_1) = 0$ strictly inside the open unit disk $\mathbb{D}$!**

> **Theorem.** For every complex polynomial $P(z) = z + a_2 z^2 + \dots + a_{10} z^{10} \in \mathbb{C}[z]$ ($a_{10} \neq 0$),
> $$\max_{P'(\zeta) = 0} \left|\frac{P(\zeta)}{\zeta}\right| \ge \frac{1}{10},$$
> with equality if and only if $P(z) = \frac{1 - (1 - c z)^{10}}{10 c}$ for some $c \in \mathbb{C} \setminus \{0\}$.

---

## Why Degree $n = 10$ Is a Qualitative Milestone

Normalizing a minimal-modulus critical point to $\zeta_1 = 1$ with remaining inverse critical points $w_2, \dots, w_9 \in \overline{\mathbb{D}}$, degree $n = 10$ is the **first degree** where the diagonal polynomial $G_{10}(w) = P(1)\big|_{(w,\dots,w)}$ vanishes **strictly inside $\mathbb{D}$**, at
$$w_0 \approx 0.123268 \pm 0.881372\, i \qquad (|w_0| \approx 0.889950 < 1).$$
As a result:
1. $P(\zeta_1)$ vanishes identically on a real-codimension-2 manifold inside $\mathbb{D}^8$ (while $10|P(\zeta_j)/\zeta_j| \approx 1.100784 > 1$ at $w_0$).
2. $P(1)$ alone fails to separate **both** $w_{(1)}$ and $w_{(2)}$ from $0$.
3. Single-variable near-$1$ wedge exclusion fails ($10|H_{10}(1, v)| = 10|G_9(v)|$ drops to $0.336 < 1$).

### Key Mathematical & Algorithmic Innovations
- **Second-Smallest Inversion GWS on $Q_2$ (Stage 1d-1) + Geometric-Mean Lemniscate Spread Theorem 2 (Stage 1d-2):** Evaluates $Q_2$ at $b = w_{(2)}$ with bounded ratio $\rho = w_{(1)}/b \in \overline{\mathbb{D}}$ to prove $|w_{(2)}| > 0.110$ globally in 4D (`25.10 s`), then uses Theorem 2 ($2 \cdot 4^9 |w_{(1)}|^8 < \prod_{k=2}^8 |w_{(k)}|$) to eliminate $|w_{(1)}| \le 0.095$ analytically.
- **Stage 0 Quantitative Local Ball at $\delta = 1/10$:** Exact $O(\delta^2 X)$ triple-product real-part estimate and sum-of-squares certificate proving $10|H_{10}^{(2)}(a,b,v)| > 1$ on $\max(|a-1|, |b-1|, |v-1|) \le 0.10$ (`stage0_H10_2_local_ball`), powering 6D pair near-$1$ wedge exclusion $W_{\mathrm{near1}} = [0.726, 1] \times [-24^\circ, +24^\circ]$ in `62.50 s`.
- **Max-Modulus $Q_j$ GWS `SafeQBoxes` (Stage 1a-Q):** Collapses the entire $82^\circ$ $P(1)=0$ interior-zero region directly in 4D via off-center closed-disk GWS (`grace_walsh_szego_closedDisk`).
- **112-Term Generalized McCormick Degree-2 Envelope + Optimal Supporting-Hyperplane Directions + SNR $Q_j$ Selection:** Certifies 100% of $\overline{\mathbb{D}}^8$ in **976.80 s (16 min 17 s)** on 10 CPU cores across **374,552,971** outward-rounded leaves.

---

## Verification Summary

| Component | Artifact | Status |
|---|---|---|
| **Lean 4.36.0 Formal Proof** | `lean/DualSmaleN10/` (`30` audited theorems, incl. `n_mul_P1Form_shift` & `dual_smale_strict_local_minimum` connecting `universal_local_quadratic_lower_bound` directly to `P1Form`) | **PASS** — `0 sorry`, `0 admit`, `0 native_decide`, `[propext, Classical.choice, Quot.sound]` only |
| **Rust Outward-Rounded Certifier** | `verifier/` (`2,494` lines, exact integer `[1260,-420,210,-126,84,-60,45,-35,28]/252`) | **PASS** — 3/3 unit tests, 100% of $\overline{\mathbb{D}}^8$ in **976.80 s** (`374,552,971` leaves, `0` uncertified) |
| **Paper (Pure 7-bit ASCII LaTeX)** | `paper/Dual_Smale_Degree_Ten.tex` / `.pdf` | **PASS** — compiled cleanly with `tectonic` |

### Breakdown of Certified Leaves & Wall Time (10 CPU cores)
| Stage | Description | Certified Leaves | Wall Time |
|---|---|---:|---:|
| **Stage 1a** | 50 GWS safe disks + 8 Max-Modulus $Q_j$ `SafeQBoxes` | 201,827 | 0.30 s |
| **Stage 1b** | 6 two-block GWS modulus thresholds ($R_3 \dots R_8$) | 2,874,347 | 5.99 s |
| **Stage 1d** | 4D $Q_2$ Inversion GWS ($|w_{(2)}| > 0.110$) + Thm. 2 ($|w_{(1)}| > 0.095$) | 11,608,152 | 25.10 s |
| **Stage 1c** | 6D Pair Near-1 wedge $[0.726, 1] \times [-24^\circ, +24^\circ]$ outside $\delta = 0.10$ | 249,334,867 | 62.50 s |
| **Stage 2** | $n_W = 1$ (112 seeds, 12,875 subtrees, `max_d = 28`) | 15,195,760 | 84.84 s |
| **Stage 3** | $n_W = 0$ mixed half-planes (65 seeds, 8,472 subtrees, `max_d = 33`) | 59,357,260 | 366.36 s |
| **Stage 4** | $n_W = 0$ same half-plane (7 seeds, 9,079 subtrees, `max_d = 32`) | 35,980,758 | 431.72 s |
| **Total** | **100% of $\overline{\mathbb{D}}^8$** | **374,552,971** | **976.80 s** |

---

## Reproducing the Proof

### 1. Lean 4.36.0 Formal Proofs & Axiom Audit
```bash
cd lean
lake exe cache get
lake build DualSmaleN10
lake env lean check_axioms.lean
```

### 2. Outward-Rounded Rust Certifier
```bash
cd verifier
cargo test --release
# Fast Stage 1 check (~95 s):
cargo run --release -- --stage1-only
# Complete unconditional certification of 100% of D^8 (~16.6 min on 10 cores):
cargo run --release
```

### 3. Paper PDF Build
```bash
cd paper
tectonic Dual_Smale_Degree_Ten.tex
```

---

## Author & License
- **Author:** Ivan Besevic (ESIEE-IT, France — `ivan.besevic@edu.esiee-it.fr`, ORCID `0009-0004-4124-1465`)
- **License:** MIT (`LICENSE`)
