# Prior-Art and Novelty Audit for Periodic T-Matrices of Prime Orders 139, 307, 313, 331, and 421

**Audit date:** 2026-12-01  
**Audited objects:** Six verified periodic circulant T-matrix quadruples across five prime orders $p \in \{139, 307, 313, 331, 421\}$ (`data/T139.{json,txt}`, `T307.{json,txt}`, `T313.{json,txt}`, `T331_fable.{json,txt}`, `T331_neon.{json,txt}`, `T421.{json,txt}`).

---

## 1. Audited Claim Ceiling

> **Scoped claim:** To the best of our primary-source audit closed 2026-12-01, this repository presents **publicly accessible, independently reproducible, and Lean 4 kernel-verified periodic T-matrix quadruples of prime orders $139$, $307$, $313$, $331$ (two non-equivalent witnesses), and $421$**, none of which was located in the audited primary surveys, public archives, or classical arithmetic construction routes. In particular, **$t = 139$** was the smallest open periodic T-matrix order remaining after $t = 127$ in Table 3 of Egan–Kotsireas–London–Ó Catháin (`arXiv:2610.27175v2`, 2026-11-03).

### Explicit Non-Claims

1. **Not aperiodic T-sequences:** Every witness has nonzero aggregate non-periodic autocorrelation (NPAF) at $> 83\%$ of positive lags (`120/138` at $139$, `256/306` at $307$, `280/312` at $313$, `280/330` & `288/330` at $331$, `382/420` at $421$). Existence of aperiodic T-sequences of these lengths remains open.
2. **Not a newly closed Cati–Pasechnik (2025) open Hadamard order $H(4n) \le 10{,}000$:** Direct divisibility checks confirm that none of $p \in \{139, 307, 313, 331, 421\}$ divides any remaining open odd $n \le 2999$ in Cati–Pasechnik Table 4.
3. **Absence in checked public sources is not a proof of non-appearance in paywalled print journals:** See the explicit $6m + 1$ caveat in Section 4.

---

## 2. Classical Arithmetic Route Analysis

We tested every classical T-sequence / T-matrix construction family summarized in Egan, Kotsireas, London & Ó Catháin (`arXiv:2610.27175v2`, Section 4, Table 3) across all five orders $p \in \{139, 307, 313, 331, 421\}$:

1. **Golay pair routes ($g$, $2g + 1$, $g + g'$):**  
   Known Golay lengths are $g = 2^a 10^b 26^c$. Since every $p$ is odd, $p = g$ is impossible. For $2g + 1 = p$, the required $g \in \{69, 153, 156, 165, 210\}$ are all non-Golay (indeed $69, 153, 165$ are odd and $156, 210$ have prime factors $3, 7$). For $g + g' = p$ with $p$ odd, we must have $g = 1$ and $g' = p - 1 \in \{138, 306, 312, 330, 420\}$, none of which is of the form $2^a 10^b 26^c$.
2. **Base sequences $\mathrm{BS}(n+1, n) \to T$-sequences of length $2n + 1$:**  
   Requires $n \in \{69, 153, 156, 165, 210\}$, all far beyond the verified frontier $n \le 43$ (and non-Golay).
3. **Turyn-type sequences $\mathrm{TT}(n) \to T$-sequences of length $3n - 1$:**  
   **Arithmetically impossible for all five orders:** every $p \in \{139, 307, 313, 331, 421\}$ satisfies $p \equiv 1 \pmod 3$, so $p + 1 \equiv 2 \pmod 3$ and $3n - 1 = p$ has no integer solution.
4. **Multiplication / composite routes (Yang, Cooper–Wallis, Zuo–Xia–Xia 2013, Xia–Zuo–Lou–Xia 2024, Xia–Xia–Seberry–Zuo 2005):**  
   All five orders $139, 307, 313, 331, 421$ are **prime**, so no nontrivial factorization $p = ab$ ($a, b > 1$) or prime-power square $p = q^2$ applies.

---

## 3. Primary Sources Checked Firsthand (2026-12-01)

1. **Egan, Kotsireas, London & Ó Catháin (2026-11-03):** *"Recent progress in the construction of Hadamard matrices"* (`arXiv:2610.27175v2`).  
   - Section 4, Table 3 explicitly lists all sporadic periodic T-matrix orders beyond T-sequences as `97, 103, 109, 151, 163, 181, 197`, with `127` then the smallest open order (`139` next smallest odd order not covered by T-sequences). None of `139, 307, 313, 331, 421` is listed.
2. **Alexander Kolpakov (`https://github.com/sashakolpakov/butson_towers`, checked firsthand 2026-12-01):**  
   - Constructs periodic T-matrices of orders `127` (`artifacts/t-matrices-127/`) and `631`.
   - **Important disambiguation for $p = 307$:** We inspected `certificates/scalar-lift/hadamard-frame-p307.json` directly on 2026-12-01. Its schema is `"exact-single-factor-SL2-parity-map-v1"` with `"parity_only": true` and `"endpoint_claimed": false`—it is an $\mathrm{SL}_2$ parity-map certificate for scalar-lift analysis, **not** a periodic T-matrix witness of order $307$.
   - No periodic T-matrix witness of order `139, 307, 313, 331,` or `421` appears in the repository.
3. **Kishan Kumar (`https://github.com/vatskishan03/Hadamard`, `t-matrices/` checked firsthand 2026-12-01):**  
   - Complete stored T-matrix archive: `9, 11, 15, 17, 19, 21, 23, 25, 29, 31, 33, 35, 37, 41, 43, 47, 49, 53, 55, 59, 67, 71, 73, 97, 101, 103, 107, 109, 113, 131, 151, 163, 181, 197`.
   - None of `139, 307, 313, 331, 421` appears.
4. **Companion repository `RequirePants/periodic-t-matrices-211` (2026-11-30):**  
   - Covers prime order `211` separately.

---

## 4. Explicit Caveat: The $6m + 1$ Literature

All five prime orders lie in the congruence class $6m + 1$:

$$139 = 6 \cdot 23 + 1,\quad 307 = 6 \cdot 51 + 1,\quad 313 = 6 \cdot 52 + 1,\quad 331 = 6 \cdot 55 + 1,\quad 421 = 6 \cdot 70 + 1.$$

- **M. Xia, T. Xia, J. Seberry & H. Qin (2017)** (*Far East J. Math. Sci.* 101(8), 1731–1749; *"Construction of T-matrices of order $6m+1$"*): prints explicit T-matrices only for $m \le 13$, $m \ne 9$ (largest order $79$) and states general prime-power $6m + 1$ existence as an **unproved conjecture**.
- **L. Lou, M. Xia & T. Xia (2019)** (*Adv. Appl. Discrete Math.* 21(2), 163–181; *"On T-matrices of order $6m+1$"*): paywalled and not inspected in full text. As also documented in `vatskishan03/Hadamard/t-matrices/README.md` and `sashakolpakov/butson_towers`, Seberry & Yamada (*Hadamard Matrices*, 2020) and Xia–Zuo–Lou–Xia (2024, *Trans. Comb.* 13) do not treat general prime orders such as `127, 139, 151, 163, 211` as unconditionally settled by it. Nevertheless, because the 2019 article could not be read firsthand, we record this explicitly as a residual prior-art caveat.
