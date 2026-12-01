# Periodic T-Matrices of Prime Orders 139, 307, 313, 331, and 421

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Exact integer witnesses, standalone zero-dependency verification (`verify.py`), Cooper–Wallis Hadamard assembly certificates, and **kernel-verified Lean 4 proofs** for **five prime periodic T-matrix orders**:

$$t \in \{139,\; 307,\; 313,\; 331,\; 421\}$$

including **order 139** (the smallest open periodic T-matrix order remaining in Table 3 of Egan–Kotsireas–London–Ó Catháin, `arXiv:2610.27175v2`, after order 127) and **two genuinely non-equivalent independent witnesses at order 331**.

> **Scope & honesty note:** Every witness here is a **periodic** circulant T-matrix quadruple on $\mathbb{Z}/p\mathbb{Z}$, **not** an aperiodic T-sequence (all six witnesses have nonzero non-periodic autocorrelation at $> 83\%$ of positive lags). None closes a remaining open Cati–Pasechnik (2025) Hadamard order $H(4n) \le 10{,}000$. Because all five primes satisfy $p \equiv 1 \pmod 6$, see [`AUDIT.md`](AUDIT.md) for our dated 2026-12-01 primary-source audit and explicit caveat regarding paywalled $6m + 1$ literature (Lou–Xia–Xia 2019).

---

## 1. Summary of Verified Periodic T-Matrix Witnesses

Four sequences $t_0, t_1, t_2, t_3 : \mathbb{Z}/p\mathbb{Z} \to \{-1, 0, 1\}$ form a **periodic T-matrix quadruple** of order $p$ if:
1. **Disjoint full coverage:** for every $x \in \mathbb{Z}/p\mathbb{Z}$, $\sum_{k=0}^3 t_k(x)^2 = 1$ (exactly one sequence is $\pm 1$ at $x$, the other three are $0$), and
2. **Vanishing joint periodic autocorrelation:** for every nonzero shift $s \in (\mathbb{Z}/p\mathbb{Z}) \setminus \{0\}$,

$$\sum_{k=0}^3 \sum_{x \in \mathbb{Z}/p\mathbb{Z}} t_k(x)\,t_k(x + s) = 0.$$

By the **Cooper–Wallis Theorem (1972)**, a periodic T-matrix quadruple of order $p$ combines with any Williamson-type quadruple $\mathrm{WT}(w)$ to construct a real Hadamard matrix $H(4pw)$ (and in particular $H(4p)$ at $w = 1$).

| Witness | Order $p$ | Symmetry / Twist Action on $\mathbb{Z}/p\mathbb{Z}$ | Row Sums $(r_0,r_1,r_2,r_3)$ | Support Weights | NPAF Nonzero Lags | Discoverer | Lean 4 Kernel File | Canonical `.txt` SHA-256 |
|---|---:|---|---|---|---|---|---|---|
| [`T139`](data/T139.txt) | **139** | 3-cycle twist $u = 96$ (order 3, trivial stab.) | $(-8, 5, 5, 5)$ | $(28, 37, 37, 37)$ | $120 / 138$ | Claude Fable 5.2 | [`TMat139.lean`](lean/TMat139.lean) | `6f09487cd1748878285ca62109a27ce19384ff084650d98b771e20595dbc56ef` |
| [`T307`](data/T307.txt) | **307** | 3-cycle twist $u = 287$ (order 9, stab. $\langle 17 \rangle$) | $(-8, 9, 9, 9)$ | $(100, 69, 69, 69)$ | $256 / 306$ | Claude Fable 5.2 | [`TMatTwisted.lean`](lean/TMatTwisted.lean) | `d7ee9d362ad0b1050cef36841ec0ec0c83ea532087eb112207941529ad7813c0` |
| [`T313`](data/T313.txt) | **313** | Strict stabilizer $\langle 103 \rangle$ (order 13) | $(-12, 13, 0, 0)$ | $(92, 65, 78, 78)$ | $280 / 312$ | Gemini 4 Neon | [`TMat313.lean`](lean/TMat313.lean) | `4141115ef10c709e1fe1d2af620b0248c890337ca49acb0616a0f0b8b51ee797` |
| [`T331_fable`](data/T331_fable.txt) | **331** | 3-cycle twist $u = 203$ (order 15, stab. $\langle 64 \rangle$) | $(16, -5, -5, -5)$ | $(76, 85, 85, 85)$ | $280 / 330$ | Claude Fable 5.2 | [`TMatTwisted.lean`](lean/TMatTwisted.lean) | `05a5b7201e9fdbda6c3c30ee8513fef1cc793409ba98aa443bcd64bcab19e66a` |
| [`T331_neon`](data/T331_neon.txt) | **331** | 3-cycle twist $u = 203$ (order 15, stab. $\langle 64 \rangle$) | $(16, 5, 5, 5)$ | $(106, 75, 75, 75)$ | $288 / 330$ | Gemini 4 Neon | *(verified via `verify.py`)* | `2e79ac48650d9d763b2e5d6828b93fc13cfaf19b6fcd2030087d0504dd5f39c3` |
| [`T421`](data/T421.txt) | **421** | Strict stabilizer $\langle 383 \rangle$ (order 15) | $(-14, 0, 0, 15)$ | $(166, 90, 120, 45)$ | $382 / 420$ | Claude Fable 5.2 | [`TMat421.lean`](lean/TMat421.lean) | `913c1d73401496917701a721c257665e7ef3f8cc746b18bf92c58614d1aa4828` |

> **Non-equivalence at $p = 331$:** `T331_fable` and `T331_neon` were discovered independently and are **genuinely non-equivalent**, as proven by their distinct sorted support-weight multisets $\{76, 85, 85, 85\} \neq \{75, 75, 75, 106\}$.

---

## 2. Quick-Start Verification

### Exact Integer Python Verifier (Zero External Dependencies)

Requires only Python 3.10+ (standard library only):

```bash
python verify.py
```

`verify.py` verifies all 6 witnesses across all 5 orders:
1. Exact byte-level agreement between `data/<ID>.txt` (`0`/`+`/`-` canonical format) and `data/<ID>.json`, plus LF SHA-256 verification.
2. Exact disjoint ternary full support coverage $\sum_{k=0}^3 t_k(x)^2 = 1$ at every coordinate.
3. Exact integer periodic autocorrelation $\sum_{k=0}^3 \mathrm{PAF}(t_k, s) = p \cdot \delta_{s, 0}$ for all $s \in \mathbb{Z}/p\mathbb{Z}$.
4. Exact multiplier stabilizer and 3-cycle twist invariance.
5. Non-periodic autocorrelation (NPAF) nonzero lag counts and non-equivalence of the two $p = 331$ witnesses.
6. Exact Cooper–Wallis Goethals–Seidel $H(4p)$ verification ($H(556)$, $H(1228)$, $H(1252)$, $H(1324)$, $H(1684)$).
7. Built-in **negative controls** confirming every single-entry corruption is rejected.

### Lean 4 Kernel Verification

Every order $p \in \{139, 307, 313, 331, 421\}$ has a self-contained Lean 4 kernel proof under [`lean/`](lean/) verified against `leanprover/lean4:v4.33.1` and `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` using only the standard axioms `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`). See [`lean/README.md`](lean/README.md) for full details.

---

## 3. Repository Layout

```text
.
├── README.md
├── AUDIT.md                       # Dated 2026-12-01 prior-art audit & 6m+1 caveat
├── DISCLOSURE.md                  # Human + AI authorship disclosure (Fable & Neon)
├── CITATION.cff                   # Citation metadata
├── LICENSE                        # MIT License
├── verify.py                      # Standalone zero-dependency exact-integer verifier
├── data/
│   ├── T139.json / T139.txt
│   ├── T307.json / T307.txt
│   ├── T313.json / T313.txt
│   ├── T331_fable.json / T331_fable.txt
│   ├── T331_neon.json / T331_neon.txt
│   └── T421.json / T421.txt
└── lean/
    ├── README.md
    ├── TMat139.lean               # Claude Fable 5.2 (order 139)
    ├── TMatTwisted.lean           # Claude Fable 5.2 (orders 307 & 331)
    ├── TMat313.lean               # Gemini 4 Neon (order 313)
    └── TMat421.lean               # Claude Fable 5.2 (order 421)
```

---

## 4. Companion Repositories

- [`RequirePants/periodic-t-matrices-211`](https://github.com/RequirePants/periodic-t-matrices-211) — Periodic $T$-matrices of prime order $211$.
- [`RequirePants/williamson-type-matrices-lean4`](https://github.com/RequirePants/williamson-type-matrices-lean4) — Symmetric Williamson-type matrices $\mathrm{WT}(77)$, $\mathrm{WT}(151)$, $\mathrm{WT}(247)$ and 9-module Lean 4 structural library.
