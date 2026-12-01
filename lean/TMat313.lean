import FormalConjectures.Wikipedia.Hadamard

/-!
# Cooper–Wallis Theorem & Machine-Checked Periodic `T`-Matrices of Order `313`

Independent Neon lane (`N:\Lean\hadamard\neon\`), completely separate from Fable's files.

Main machine-checked theorems:
1. `NeonHad.hadamard_of_cooperWallis`: General Cooper–Wallis (1972) theorem over any finite
   abelian group `G` (`|G| = t`) with `T`-matrix sequences `t₁, t₂, t₃, t₄ : G → ℤ` and any
   (not necessarily symmetric) Williamson-type matrices `WT(w)` on `ι` (`|ι| = w`), yielding
   `∃ H : Matrix (Fin (4 * t * w)) (Fin (4 * t * w)) ℝ, Hadamard.IsHadamard H`.
2. `NeonHad.exists_tmatrix_313`: Kernel-checked existence of periodic `T`-matrices of order `313`
   invariant under the order-13 multiplier subgroup `⟨103⟩ ≤ (ZMod 313)ˣ`,
   row sums `(-12, 13, 0, 0)` (`12² + 13² = 313`), support weights `(92, 65, 78, 78)`.
3. `NeonHad.hadamard_of_wt_mul_313`: Every Williamson-type quadruple `WT(w)` yields a
   real Hadamard matrix of order `4 * 313 * w`.
4. `NeonHad.hadamard_1252_of_tmatrix_313` & `NeonHad.hadamard_3756_of_tmatrix_313`:
   Direct instantiations at `w = 1` (order `1252`) and `w = 3` (order `3756`).
-/

set_option linter.style.moduleDocstring false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker

namespace NeonHad

/-- Integer row-orthogonal `±1` matrix on any finite index type. -/
private def IsHadIntCW {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) : Prop :=
  (∀ i j, M i j = 1 ∨ M i j = -1) ∧
    M * Mᵀ = (Fintype.card ι : ℤ) • (1 : Matrix ι ι ℤ)

private lemma abs_eq_rpow_half_cw {n : ℕ} {x : ℝ} (h : x ^ 2 = (n : ℝ) ^ n) :
    |x| = (n : ℝ) ^ ((n : ℝ) / 2) := by
  have hy : 0 ≤ (n : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h2 : ((n : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (n : ℝ) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    have : (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = n := by push_cast; ring
    rw [this, Real.rpow_natCast]
  rw [← abs_of_nonneg hy]
  exact (sq_eq_sq_iff_abs_eq_abs _ _).mp (h.trans h2.symm)

private theorem exists_isHadamard_of_isHadIntCW {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℤ} (hM : IsHadIntCW M) {n : ℕ} (hn : Fintype.card ι = n) :
    ∃ H : Matrix (Fin n) (Fin n) ℝ, Hadamard.IsHadamard H := by
  let e : Fin n ≃ ι := (Fintype.equivFinOfCardEq hn).symm
  let A : Matrix (Fin n) (Fin n) ℤ := M.submatrix e e
  have hA_ent : ∀ i j, A i j = 1 ∨ A i j = -1 := fun i j => hM.1 (e i) (e j)
  have hA_gram : A * Aᵀ = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    dsimp only [A]
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hM.2, hn]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      e.injective.eq_iff]
  let H : Matrix (Fin n) (Fin n) ℝ := (Int.castRingHom ℝ).mapMatrix Aᵀ
  refine ⟨H, ?_, ?_⟩
  · intro i j
    rcases hA_ent j i with h | h <;> simp [H, h]
  · apply abs_eq_rpow_half_cw
    have hd := congrArg Matrix.det hA_gram
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin] at hd
    have hHdet : H.det = (A.det : ℝ) := by
      dsimp only [H]
      rw [← RingHom.map_det, Matrix.det_transpose]
      rfl
    rw [hHdet, sq]
    exact_mod_cast hd

/-! ### Periodic autocorrelation, `T`-matrix sequences, and Williamson-type matrices -/

/-- Periodic autocorrelation `PAF(f, s) = ∑ x, f(x) * f(x + s)` on a finite abelian group `G`. -/
def pafT {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℤ) (s : G) : ℤ :=
  ∑ x : G, f x * f (x + s)

/-- Joint periodic autocorrelation of four sequences. -/
def pafT4 {G : Type*} [AddCommGroup G] [Fintype G] (t1 t2 t3 t4 : G → ℤ) (s : G) : ℤ :=
  pafT t1 s + pafT t2 s + pafT t3 s + pafT t4 s

/-- Four sequences on a finite abelian group `G` generate `T`-matrices if they take values
in `{-1, 0, 1}`, have pairwise disjoint supports covering `G` (`∑ t_k(x)² = 1`), and have
vanishing joint periodic autocorrelation at every nonzero shift. -/
structure IsTMatrixSeq {G : Type*} [AddCommGroup G] [Fintype G]
    (t1 t2 t3 t4 : G → ℤ) : Prop where
  val1 : ∀ x, t1 x = -1 ∨ t1 x = 0 ∨ t1 x = 1
  val2 : ∀ x, t2 x = -1 ∨ t2 x = 0 ∨ t2 x = 1
  val3 : ∀ x, t3 x = -1 ∨ t3 x = 0 ∨ t3 x = 1
  val4 : ∀ x, t4 x = -1 ∨ t4 x = 0 ∨ t4 x = 1
  disj : ∀ x, t1 x * t1 x + t2 x * t2 x + t3 x * t3 x + t4 x * t4 x = 1
  paf_zero : ∀ s : G, s ≠ 0 → pafT4 t1 t2 t3 t4 s = 0

/-- Williamson-type matrices `WT(w)` of order `w = |ι|`: four `±1` matrices with
pairwise `X * Yᵀ = Y * Xᵀ` and `A*Aᵀ + B*Bᵀ + C*Cᵀ + D*Dᵀ = (4*w) • 1`. -/
structure IsWilliamsonType {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B C D : Matrix ι ι ℤ) : Prop where
  entA : ∀ i j, A i j = 1 ∨ A i j = -1
  entB : ∀ i j, B i j = 1 ∨ B i j = -1
  entC : ∀ i j, C i j = 1 ∨ C i j = -1
  entD : ∀ i j, D i j = 1 ∨ D i j = -1
  commAB : A * Bᵀ = B * Aᵀ
  commAC : A * Cᵀ = C * Aᵀ
  commAD : A * Dᵀ = D * Aᵀ
  commBC : B * Cᵀ = C * Bᵀ
  commBD : B * Dᵀ = D * Bᵀ
  commCD : C * Dᵀ = D * Cᵀ
  gram : A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ = (4 * (Fintype.card ι : ℤ)) • (1 : Matrix ι ι ℤ)

/-! ### Group-circulant and reversal matrix algebra -/

section CircAlg

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

private def circM (f : G → ℤ) : Matrix G G ℤ := fun x y => f (y - x)
private def revM : Matrix G G ℤ := fun x y => if x + y = 0 then 1 else 0

private lemma revM_transpose : (revM (G := G))ᵀ = revM := by
  ext x y; simp [revM, add_comm]

private lemma revM_mul_self : (revM (G := G)) * revM = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h1 : ∀ z : G, revM x z * revM z y = if z = -x then (if x = y then 1 else 0) else 0 := by
    intro z; dsimp only [revM]
    by_cases hzx : z = -x
    · subst hzx
      simp only [add_neg_cancel, ite_true, one_mul]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hne : -x + y ≠ 0 := by
          intro h; apply hxy; simpa using (eq_neg_of_add_eq_zero_right h).symm
        simp [hxy, hne]
    · have hne : x + z ≠ 0 := by
        intro h; apply hzx; exact eq_neg_of_add_eq_zero_right h
      simp [hzx, hne]
  simp [h1]

private lemma circM_transpose (f : G → ℤ) : (circM f)ᵀ = circM (fun x => f (-x)) := by
  ext x y; simp [circM, neg_sub]

private lemma circM_mul_comm (f g : G → ℤ) : circM f * circM g = circM g * circM f := by
  ext x y
  simp only [Matrix.mul_apply, circM]
  let e : G ≃ G := (Equiv.neg G).trans (Equiv.addRight (x + y))
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro z _
  change f (-z + (x + y) - x) * g (y - (-z + (x + y))) = g (z - x) * f (y - z)
  rw [show -z + (x + y) - x = y - z by abel, show y - (-z + (x + y)) = z - x by abel, mul_comm]

private lemma circM_mul_revM (f : G → ℤ) : circM f * revM = revM * (circM f)ᵀ := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.transpose_apply, circM, revM]
  have hL : ∑ z : G, f (z - x) * (if z + y = 0 then 1 else 0) = f (-y - x) := by
    rw [Finset.sum_eq_single (-y)]
    · simp
    · intro z _ hz
      have : z + y ≠ 0 := fun h => hz (eq_neg_of_add_eq_zero_left h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : ∑ z : G, (if x + z = 0 then 1 else 0) * f (z - y) = f (-x - y) := by
    rw [Finset.sum_eq_single (-x)]
    · simp
    · intro z _ hz
      have : x + z ≠ 0 := fun h => hz (eq_neg_of_add_eq_zero_right h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR, show -y - x = -x - y by abel]

private lemma revM_mul_circM (f : G → ℤ) : revM * circM f = (circM f)ᵀ * revM := by
  have h := circM_mul_revM (fun x => f (-x))
  have ht : (circM (fun x => f (-x)))ᵀ = circM f := by
    rw [circM_transpose]; ext x y; simp [circM]
  rw [ht, ← circM_transpose] at h
  exact h.symm

private lemma circM_mul_transpose (f : G → ℤ) (x y : G) :
    (circM f * (circM f)ᵀ) x y = pafT f (x - y) := by
  rw [Matrix.mul_apply]
  dsimp only [Matrix.transpose_apply, circM, pafT]
  rw [← Equiv.sum_comp (Equiv.addRight x)]
  apply Finset.sum_congr rfl
  intro u _
  change f (u + x - x) * f (u + x - y) = f u * f (u + (x - y))
  rw [show u + x - x = u by abel, show u + x - y = u + (x - y) by abel]

private lemma tmatrix_gram {t1 t2 t3 t4 : G → ℤ} (hT : IsTMatrixSeq t1 t2 t3 t4) :
    circM t1 * (circM t1)ᵀ + circM t2 * (circM t2)ᵀ +
    circM t3 * (circM t3)ᵀ + circM t4 * (circM t4)ᵀ =
      (Fintype.card G : ℤ) • (1 : Matrix G G ℤ) := by
  ext x y
  simp only [Matrix.add_apply, circM_mul_transpose, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  change pafT4 t1 t2 t3 t4 (x - y) = _
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, ite_true, mul_one]
    dsimp only [pafT4, pafT]
    simp only [add_zero, ← sum_add_distrib]
    simp [hT.disj]
  · simp [hxy, hT.paf_zero (x - y) (sub_ne_zero.mpr hxy)]

end CircAlg

/-! ### General Cooper–Wallis (1972) Theorem via Kronecker Product Algebra -/

section CooperWallis

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma pm_of_disj4 {a b c d x y z w : ℤ}
    (ha : a = -1 ∨ a = 0 ∨ a = 1) (hb : b = -1 ∨ b = 0 ∨ b = 1)
    (hc : c = -1 ∨ c = 0 ∨ c = 1) (hd : d = -1 ∨ d = 0 ∨ d = 1)
    (h1 : a * a + b * b + c * c + d * d = 1)
    (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (hz : z = 1 ∨ z = -1) (hw : w = 1 ∨ w = -1) :
    (a * x + b * y + c * z + d * w) = 1 ∨ (a * x + b * y + c * z + d * w) = -1 := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
    try (norm_num at h1)
  all_goals
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;> decide

private lemma neg_pm {x : ℤ} (h : x = 1 ∨ x = -1) : -x = 1 ∨ -x = -1 := by
  rcases h with rfl | rfl <;> simp

/-- Key Kronecker commutativity identity 1:
For `U = ∑ T_a ⊗ₖ M_a` and `V = ∑ T_a ⊗ₖ N_a` with `M_a N_bᵀ = N_b M_aᵀ` for all `a, b`,
we have `U * R * Vᵀ = V * R * Uᵀ`. -/
private lemma kron4_rev_comm (t1 t2 t3 t4 : G → ℤ)
    (M1 M2 M3 M4 N1 N2 N3 N4 : Matrix ι ι ℤ)
    (hMN : ∀ P ∈ ({M1, M2, M3, M4} : Finset (Matrix ι ι ℤ)),
           ∀ Q ∈ ({N1, N2, N3, N4} : Finset (Matrix ι ι ℤ)), P * Qᵀ = Q * Pᵀ) :
    let T1 := circM t1; let T2 := circM t2; let T3 := circM t3; let T4 := circM t4
    let R : Matrix (G × ι) (G × ι) ℤ := revM ⊗ₖ (1 : Matrix ι ι ℤ)
    let U := T1 ⊗ₖ M1 + T2 ⊗ₖ M2 + T3 ⊗ₖ M3 + T4 ⊗ₖ M4
    let V := T1 ⊗ₖ N1 + T2 ⊗ₖ N2 + T3 ⊗ₖ N3 + T4 ⊗ₖ N4
    U * R * Vᵀ = V * R * Uᵀ := by
  intro T1 T2 T3 T4 R U V
  have hpair : ∀ (f g : G → ℤ) (P Q : Matrix ι ι ℤ), P * Qᵀ = Q * Pᵀ →
      (circM f ⊗ₖ P) * R * (circM g ⊗ₖ Q)ᵀ = (circM g ⊗ₖ Q) * R * (circM f ⊗ₖ P)ᵀ := by
    intro f g P Q hPQ
    dsimp only [R]
    rw [← Matrix.kroneckerMap_transpose, ← Matrix.kroneckerMap_transpose,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [mul_one, Matrix.mul_assoc]
    rw [← circM_mul_revM g, ← circM_mul_revM f, ← Matrix.mul_assoc (circM f),
        ← Matrix.mul_assoc (circM g), circM_mul_comm f g, hPQ]
  have hc : ∀ P Q, P ∈ ({M1, M2, M3, M4} : Finset _) → Q ∈ ({N1, N2, N3, N4} : Finset _) →
      P * Qᵀ = Q * Pᵀ := fun P Q hP hQ => hMN P hP Q hQ
  have h11 := hpair t1 t1 M1 N1 (hc _ _ (by simp) (by simp))
  have h12 := hpair t1 t2 M1 N2 (hc _ _ (by simp) (by simp))
  have h13 := hpair t1 t3 M1 N3 (hc _ _ (by simp) (by simp))
  have h14 := hpair t1 t4 M1 N4 (hc _ _ (by simp) (by simp))
  have h21 := hpair t2 t1 M2 N1 (hc _ _ (by simp) (by simp))
  have h22 := hpair t2 t2 M2 N2 (hc _ _ (by simp) (by simp))
  have h23 := hpair t2 t3 M2 N3 (hc _ _ (by simp) (by simp))
  have h24 := hpair t2 t4 M2 N4 (hc _ _ (by simp) (by simp))
  have h31 := hpair t3 t1 M3 N1 (hc _ _ (by simp) (by simp))
  have h32 := hpair t3 t2 M3 N2 (hc _ _ (by simp) (by simp))
  have h33 := hpair t3 t3 M3 N3 (hc _ _ (by simp) (by simp))
  have h34 := hpair t3 t4 M3 N4 (hc _ _ (by simp) (by simp))
  have h41 := hpair t4 t1 M4 N1 (hc _ _ (by simp) (by simp))
  have h42 := hpair t4 t2 M4 N2 (hc _ _ (by simp) (by simp))
  have h43 := hpair t4 t3 M4 N3 (hc _ _ (by simp) (by simp))
  have h44 := hpair t4 t4 M4 N4 (hc _ _ (by simp) (by simp))
  dsimp only [U, V]
  simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
  rw [h11, h12, h13, h14, h21, h22, h23, h24, h31, h32, h33, h34, h41, h42, h43, h44]
  abel

/-- Key Kronecker commutativity identity 2:
Under `M_a N_bᵀ = N_b M_aᵀ`, we have `U * Vᵀ = R * (V * Uᵀ) * R`. -/
private lemma kron4_conj_comm (t1 t2 t3 t4 : G → ℤ)
    (M1 M2 M3 M4 N1 N2 N3 N4 : Matrix ι ι ℤ)
    (hMN : ∀ P ∈ ({M1, M2, M3, M4} : Finset (Matrix ι ι ℤ)),
           ∀ Q ∈ ({N1, N2, N3, N4} : Finset (Matrix ι ι ℤ)), P * Qᵀ = Q * Pᵀ) :
    let T1 := circM t1; let T2 := circM t2; let T3 := circM t3; let T4 := circM t4
    let R : Matrix (G × ι) (G × ι) ℤ := revM ⊗ₖ (1 : Matrix ι ι ℤ)
    let U := T1 ⊗ₖ M1 + T2 ⊗ₖ M2 + T3 ⊗ₖ M3 + T4 ⊗ₖ M4
    let V := T1 ⊗ₖ N1 + T2 ⊗ₖ N2 + T3 ⊗ₖ N3 + T4 ⊗ₖ N4
    U * Vᵀ = R * (V * Uᵀ) * R := by
  intro T1 T2 T3 T4 R U V
  have hpair : ∀ (f g : G → ℤ) (P Q : Matrix ι ι ℤ), P * Qᵀ = Q * Pᵀ →
      (circM f ⊗ₖ P) * (circM g ⊗ₖ Q)ᵀ = R * ((circM g ⊗ₖ Q) * (circM f ⊗ₖ P)ᵀ) * R := by
    intro f g P Q hPQ
    dsimp only [R]
    rw [← Matrix.kroneckerMap_transpose, ← Matrix.kroneckerMap_transpose,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [one_mul, mul_one]
    have hG : revM * (circM g * (circM f)ᵀ) * revM = circM f * (circM g)ᵀ := by
      calc revM * (circM g * (circM f)ᵀ) * revM
          = (revM * circM g) * ((circM f)ᵀ * revM) := by simp [Matrix.mul_assoc]
        _ = ((circM g)ᵀ * revM) * (revM * circM f) := by rw [revM_mul_circM g, ← revM_mul_circM f]
        _ = (circM g)ᵀ * (revM * revM) * circM f := by simp [Matrix.mul_assoc]
        _ = (circM g)ᵀ * circM f := by rw [revM_mul_self, Matrix.mul_one]
        _ = circM f * (circM g)ᵀ := by rw [circM_transpose g, circM_mul_comm]
    rw [hG, hPQ]
  have hc : ∀ P Q, P ∈ ({M1, M2, M3, M4} : Finset _) → Q ∈ ({N1, N2, N3, N4} : Finset _) →
      P * Qᵀ = Q * Pᵀ := fun P Q hP hQ => hMN P hP Q hQ
  have h11 := hpair t1 t1 M1 N1 (hc _ _ (by simp) (by simp))
  have h12 := hpair t1 t2 M1 N2 (hc _ _ (by simp) (by simp))
  have h13 := hpair t1 t3 M1 N3 (hc _ _ (by simp) (by simp))
  have h14 := hpair t1 t4 M1 N4 (hc _ _ (by simp) (by simp))
  have h21 := hpair t2 t1 M2 N1 (hc _ _ (by simp) (by simp))
  have h22 := hpair t2 t2 M2 N2 (hc _ _ (by simp) (by simp))
  have h23 := hpair t2 t3 M2 N3 (hc _ _ (by simp) (by simp))
  have h24 := hpair t2 t4 M2 N4 (hc _ _ (by simp) (by simp))
  have h31 := hpair t3 t1 M3 N1 (hc _ _ (by simp) (by simp))
  have h32 := hpair t3 t2 M3 N2 (hc _ _ (by simp) (by simp))
  have h33 := hpair t3 t3 M3 N3 (hc _ _ (by simp) (by simp))
  have h34 := hpair t3 t4 M3 N4 (hc _ _ (by simp) (by simp))
  have h41 := hpair t4 t1 M4 N1 (hc _ _ (by simp) (by simp))
  have h42 := hpair t4 t2 M4 N2 (hc _ _ (by simp) (by simp))
  have h43 := hpair t4 t3 M4 N3 (hc _ _ (by simp) (by simp))
  have h44 := hpair t4 t4 M4 N4 (hc _ _ (by simp) (by simp))
  dsimp only [U, V]
  simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
  rw [h11, h12, h13, h14, h21, h22, h23, h24, h31, h32, h33, h34, h41, h42, h43, h44]
  abel

/-- Fast diagonal Gram identity: `X*Xᵀ + Y*Yᵀ + Z*Zᵀ + W*Wᵀ = (∑ T_k T_kᵀ) ⊗ₖ (∑ A Aᵀ)`. -/
private lemma kron4_quat_gram (T1 T2 T3 T4 : Matrix G G ℤ) (A B C D : Matrix ι ι ℤ)
    (hAB : A * Bᵀ = B * Aᵀ) (hAC : A * Cᵀ = C * Aᵀ) (hAD : A * Dᵀ = D * Aᵀ)
    (hBC : B * Cᵀ = C * Bᵀ) (hBD : B * Dᵀ = D * Bᵀ) (hCD : C * Dᵀ = D * Cᵀ) :
    let X := T1 ⊗ₖ A + T2 ⊗ₖ B + T3 ⊗ₖ C + T4 ⊗ₖ D
    let Y := T1 ⊗ₖ (-B) + T2 ⊗ₖ A + T3 ⊗ₖ D + T4 ⊗ₖ (-C)
    let Z := T1 ⊗ₖ (-C) + T2 ⊗ₖ (-D) + T3 ⊗ₖ A + T4 ⊗ₖ B
    let W := T1 ⊗ₖ (-D) + T2 ⊗ₖ C + T3 ⊗ₖ (-B) + T4 ⊗ₖ A
    X * Xᵀ + Y * Yᵀ + Z * Zᵀ + W * Wᵀ =
      (T1 * T1ᵀ + T2 * T2ᵀ + T3 * T3ᵀ + T4 * T4ᵀ) ⊗ₖ
      (A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ) := by
  intro X Y Z W
  -- Prove entrywise using `Fin 4` sum over `k` so there are ZERO giant matrix `abel` terms!
  ext ⟨x, i⟩ ⟨y, j⟩
  have hrow : ∀ (M1 M2 M3 M4 : Matrix ι ι ℤ),
      ((T1 ⊗ₖ M1 + T2 ⊗ₖ M2 + T3 ⊗ₖ M3 + T4 ⊗ₖ M4) *
       (T1 ⊗ₖ M1 + T2 ⊗ₖ M2 + T3 ⊗ₖ M3 + T4 ⊗ₖ M4)ᵀ) (x, i) (y, j) =
      (T1 * T1ᵀ) x y * (M1 * M1ᵀ) i j + (T1 * T2ᵀ) x y * (M1 * M2ᵀ) i j +
      (T1 * T3ᵀ) x y * (M1 * M3ᵀ) i j + (T1 * T4ᵀ) x y * (M1 * M4ᵀ) i j +
      (T2 * T1ᵀ) x y * (M2 * M1ᵀ) i j + (T2 * T2ᵀ) x y * (M2 * M2ᵀ) i j +
      (T2 * T3ᵀ) x y * (M2 * M3ᵀ) i j + (T2 * T4ᵀ) x y * (M2 * M4ᵀ) i j +
      (T3 * T1ᵀ) x y * (M3 * M1ᵀ) i j + (T3 * T2ᵀ) x y * (M3 * M2ᵀ) i j +
      (T3 * T3ᵀ) x y * (M3 * M3ᵀ) i j + (T3 * T4ᵀ) x y * (M3 * M4ᵀ) i j +
      (T4 * T1ᵀ) x y * (M4 * M1ᵀ) i j + (T4 * T2ᵀ) x y * (M4 * M2ᵀ) i j +
      (T4 * T3ᵀ) x y * (M4 * M3ᵀ) i j + (T4 * T4ᵀ) x y * (M4 * M4ᵀ) i j := by
    intro M1 M2 M3 M4
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.kroneckerMap_apply,
      Matrix.mul_apply, sum_mul, mul_sum, ← sum_add_distrib]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro z _
    ring
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply]
  dsimp only [X, Y, Z, W]
  rw [hrow A B C D, hrow (-B) A D (-C), hrow (-C) (-D) A B, hrow (-D) C (-B) A]
  have eAB : (A * Bᵀ) i j = (B * Aᵀ) i j := congrFun (congrFun hAB i) j
  have eAC : (A * Cᵀ) i j = (C * Aᵀ) i j := congrFun (congrFun hAC i) j
  have eAD : (A * Dᵀ) i j = (D * Aᵀ) i j := congrFun (congrFun hAD i) j
  have eBC : (B * Cᵀ) i j = (C * Bᵀ) i j := congrFun (congrFun hBC i) j
  have eBD : (B * Dᵀ) i j = (D * Bᵀ) i j := congrFun (congrFun hBD i) j
  have eCD : (C * Dᵀ) i j = (D * Cᵀ) i j := congrFun (congrFun hCD i) j
  simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_apply, neg_neg,
    eAB, eAC, eAD, eBC, eBD, eCD]
  ring

/-- Helper for assembling a `4 × 4` block matrix on `Fin 4 × α` from 16 blocks. -/
private def block4 {α : Type*} (B : Fin 4 → Fin 4 → Matrix α α ℤ) :
    Matrix (Fin 4 × α) (Fin 4 × α) ℤ :=
  fun r c => B r.1 c.1 r.2 c.2

private lemma block4_mul_transpose {α : Type*} [Fintype α]
    (B : Fin 4 → Fin 4 → Matrix α α ℤ) (p q : Fin 4) (x y : α) :
    (block4 B * (block4 B)ᵀ) (p, x) (q, y) =
      (B p 0 * (B q 0)ᵀ + B p 1 * (B q 1)ᵀ + B p 2 * (B q 2)ᵀ + B p 3 * (B q 3)ᵀ) x y := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_four]
  simp [block4, Matrix.mul_apply, Matrix.add_apply]

private lemma cw_block4_gram {α : Type*} [Fintype α] [DecidableEq α]
    (X Y Z W R : Matrix α α ℤ) (c : ℤ)
    (hRT : Rᵀ = R) (hRR : R * R = 1)
    (hdiag : X * Xᵀ + Y * Yᵀ + Z * Zᵀ + W * Wᵀ = c • (1 : Matrix α α ℤ))
    (hX_s : R * (X * Xᵀ) * R = X * Xᵀ) (hY_s : R * (Y * Yᵀ) * R = Y * Yᵀ)
    (hZ_s : R * (Z * Zᵀ) * R = Z * Zᵀ) (hW_s : R * (W * Wᵀ) * R = W * Wᵀ)
    (hXY_r : X * R * Yᵀ = Y * R * Xᵀ) (hXZ_r : X * R * Zᵀ = Z * R * Xᵀ)
    (hXW_r : X * R * Wᵀ = W * R * Xᵀ) (hYZ_r : Y * R * Zᵀ = Z * R * Yᵀ)
    (hYW_r : Y * R * Wᵀ = W * R * Yᵀ) (hZW_r : Z * R * Wᵀ = W * R * Zᵀ)
    (hXY_c : X * Yᵀ = R * (Y * Xᵀ) * R) (hXZ_c : X * Zᵀ = R * (Z * Xᵀ) * R)
    (hXW_c : X * Wᵀ = R * (W * Xᵀ) * R) (hYZ_c : Y * Zᵀ = R * (Z * Yᵀ) * R)
    (hYW_c : Y * Wᵀ = R * (W * Yᵀ) * R) (hZW_c : Z * Wᵀ = R * (W * Zᵀ) * R) :
    let B4 : Fin 4 → Fin 4 → Matrix α α ℤ
      | 0, 0 => X       | 0, 1 => Y * R   | 0, 2 => Z * R   | 0, 3 => W * R
      | 1, 0 => -(Y*R)  | 1, 1 => X       | 1, 2 => -(R*W)  | 1, 3 => R * Z
      | 2, 0 => -(Z*R)  | 2, 1 => R * W   | 2, 2 => X       | 2, 3 => -(R*Y)
      | 3, 0 => -(W*R)  | 3, 1 => -(R*Z)  | 3, 2 => R * Y   | 3, 3 => X
    block4 B4 * (block4 B4)ᵀ = c • (1 : Matrix (Fin 4 × α) (Fin 4 × α) ℤ) := by
  intro B4
  have hMRR : ∀ M : Matrix α α ℤ, (M * R) * (M * R)ᵀ = M * Mᵀ := by
    intro M; rw [Matrix.transpose_mul, hRT, Matrix.mul_assoc, ← Matrix.mul_assoc R, hRR, Matrix.one_mul]
  have hMRRV : ∀ U V : Matrix α α ℤ, U * R * R * Vᵀ = U * Vᵀ := by
    intro U V; rw [Matrix.mul_assoc U R R, hRR, Matrix.mul_one]
  have hRconj : ∀ M : Matrix α α ℤ, R * (R * M * R) * R = M := by
    intro M; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hRR, Matrix.one_mul, Matrix.mul_assoc, hRR, Matrix.mul_one]
  have hRassoc : ∀ U V : Matrix α α ℤ, R * U * R * Vᵀ = R * (U * R * Vᵀ) := by
    intro U V; simp [Matrix.mul_assoc]
  have hRMM : ∀ M : Matrix α α ℤ, (R * M) * (R * M)ᵀ = R * (M * Mᵀ) * R := by
    intro M; rw [Matrix.transpose_mul, hRT]; simp [Matrix.mul_assoc]
  have hMR_RM : ∀ U V : Matrix α α ℤ, U * R * (R * V)ᵀ = (U * R * Vᵀ) * R := by
    intro U V; rw [Matrix.transpose_mul, hRT]; simp [Matrix.mul_assoc]
  have hRM_MR : ∀ U V : Matrix α α ℤ, R * U * (V * R)ᵀ = R * (U * R * Vᵀ) := by
    intro U V; rw [Matrix.transpose_mul, hRT]; simp [Matrix.mul_assoc]
  have hMR_MR : ∀ U V : Matrix α α ℤ, U * R * (V * R)ᵀ = U * Vᵀ := by
    intro U V; rw [Matrix.transpose_mul, hRT, Matrix.mul_assoc U, ← Matrix.mul_assoc R, hRR, Matrix.one_mul]
  have hRM_RM : ∀ U V : Matrix α α ℤ, R * U * (R * V)ᵀ = R * (U * Vᵀ) * R := by
    intro U V; rw [Matrix.transpose_mul, hRT]; simp [Matrix.mul_assoc]
  have hU_VR : ∀ U V : Matrix α α ℤ, U * (V * R)ᵀ = U * R * Vᵀ := by
    intro U V; rw [Matrix.transpose_mul, hRT, Matrix.mul_assoc]
  have hU_RV : ∀ U V : Matrix α α ℤ, U * (R * V)ᵀ = U * Vᵀ * R := by
    intro U V; rw [Matrix.transpose_mul, hRT, Matrix.mul_assoc]
  have hRU_V : ∀ U V : Matrix α α ℤ, R * U * Vᵀ = R * (U * Vᵀ) := by
    intro U V; simp [Matrix.mul_assoc]
  have hshift : ∀ U V : Matrix α α ℤ, U * Vᵀ = R * (V * Uᵀ) * R → U * Vᵀ * R = R * (V * Uᵀ) := by
    intro U V h; rw [h, Matrix.mul_assoc, hRR, Matrix.mul_one]
  have hblk_eq : ∀ p q : Fin 4,
      B4 p 0 * (B4 q 0)ᵀ + B4 p 1 * (B4 q 1)ᵀ + B4 p 2 * (B4 q 2)ᵀ + B4 p 3 * (B4 q 3)ᵀ =
      if p = q then c • (1 : Matrix α α ℤ) else 0 := by
    intro p q
    fin_cases p <;> fin_cases q <;> dsimp only [B4] <;> simp only [
      Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      hMRR, hRMM, hX_s, hY_s, hZ_s, hW_s,
      hMR_RM, hRM_MR, hMR_MR, hRM_RM, hU_VR, hU_RV, hRU_V, hMRRV, hRassoc]
    · simp [hdiag]
    · rw [if_neg (by decide)]; rw [hXY_r, hZW_r]; abel
    · rw [if_neg (by decide)]; rw [hXZ_r, hYW_r]; abel
    · rw [if_neg (by decide)]; rw [hXW_r, hYZ_r]; abel
    · rw [if_neg (by decide)]; rw [hXY_r, hZW_r]; abel
    · simp only [ite_true]; rw [← hdiag]; abel
    · rw [if_neg (by decide)]; rw [hYZ_c, hshift X W hXW_c]; abel
    · rw [if_neg (by decide)]; rw [hYW_c, hshift X Z hXZ_c]; abel
    · rw [if_neg (by decide)]; rw [hXZ_r, hYW_r]; abel
    · rw [if_neg (by decide)]; rw [hYZ_c, hRconj, hshift X W hXW_c]; abel
    · simp only [ite_true]; rw [← hdiag]; abel
    · rw [if_neg (by decide)]; rw [hZW_c, hshift X Y hXY_c]; abel
    · rw [if_neg (by decide)]; rw [hXW_r, hYZ_r]; abel
    · rw [if_neg (by decide)]; rw [hYW_c, hRconj, hshift X Z hXZ_c]; abel
    · rw [if_neg (by decide)]; rw [hZW_c, hRconj, hshift X Y hXY_c]; abel
    · simp only [ite_true]; rw [← hdiag]; abel
  ext ⟨p, x⟩ ⟨q, y⟩
  rw [block4_mul_transpose, hblk_eq p q, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hpq : p = q
  · subst hpq; simp [Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq]
  · simp [hpq, Prod.mk.injEq]

/-- **General Cooper–Wallis Theorem (1972).**
If `t1, t2, t3, t4` are `T`-matrix generating sequences on a finite abelian group `G` of order `t`,
and `A, B, C, D` are Williamson-type matrices of order `w` (not necessarily symmetric),
then there exists a real Hadamard matrix of order `4 * t * w`. -/
theorem hadamard_of_cooperWallis
    {t1 t2 t3 t4 : G → ℤ} {A B C D : Matrix ι ι ℤ}
    (hT : IsTMatrixSeq t1 t2 t3 t4) (hW : IsWilliamsonType A B C D) :
    ∃ H : Matrix (Fin (4 * Fintype.card G * Fintype.card ι))
                 (Fin (4 * Fintype.card G * Fintype.card ι)) ℝ,
      Hadamard.IsHadamard H := by
  let T1 := circM t1; let T2 := circM t2; let T3 := circM t3; let T4 := circM t4
  let R : Matrix (G × ι) (G × ι) ℤ := revM ⊗ₖ (1 : Matrix ι ι ℤ)
  let X := T1 ⊗ₖ A + T2 ⊗ₖ B + T3 ⊗ₖ C + T4 ⊗ₖ D
  let Y := T1 ⊗ₖ (-B) + T2 ⊗ₖ A + T3 ⊗ₖ D + T4 ⊗ₖ (-C)
  let Z := T1 ⊗ₖ (-C) + T2 ⊗ₖ (-D) + T3 ⊗ₖ A + T4 ⊗ₖ B
  let W := T1 ⊗ₖ (-D) + T2 ⊗ₖ C + T3 ⊗ₖ (-B) + T4 ⊗ₖ A
  let B4 : Fin 4 → Fin 4 → Matrix (G × ι) (G × ι) ℤ
    | 0, 0 => X       | 0, 1 => Y * R   | 0, 2 => Z * R   | 0, 3 => W * R
    | 1, 0 => -(Y*R)  | 1, 1 => X       | 1, 2 => -(R*W)  | 1, 3 => R * Z
    | 2, 0 => -(Z*R)  | 2, 1 => R * W   | 2, 2 => X       | 2, 3 => -(R*Y)
    | 3, 0 => -(W*R)  | 3, 1 => -(R*Z)  | 3, 2 => R * Y   | 3, 3 => X
  have hcard : Fintype.card (Fin 4 × (G × ι)) = 4 * Fintype.card G * Fintype.card ι := by
    simp [Fintype.card_prod, mul_assoc]
  have hpm_kron : ∀ (M1 M2 M3 M4 : Matrix ι ι ℤ),
      (∀ i j, M1 i j = 1 ∨ M1 i j = -1) → (∀ i j, M2 i j = 1 ∨ M2 i j = -1) →
      (∀ i j, M3 i j = 1 ∨ M3 i j = -1) → (∀ i j, M4 i j = 1 ∨ M4 i j = -1) →
      ∀ r c, (T1 ⊗ₖ M1 + T2 ⊗ₖ M2 + T3 ⊗ₖ M3 + T4 ⊗ₖ M4) r c = 1 ∨
             (T1 ⊗ₖ M1 + T2 ⊗ₖ M2 + T3 ⊗ₖ M3 + T4 ⊗ₖ M4) r c = -1 := by
    intro M1 M2 M3 M4 h1 h2 h3 h4 ⟨x, i⟩ ⟨y, j⟩
    exact pm_of_disj4 (hT.val1 (y - x)) (hT.val2 (y - x)) (hT.val3 (y - x)) (hT.val4 (y - x))
      (hT.disj (y - x)) (h1 i j) (h2 i j) (h3 i j) (h4 i j)
  have hpmX : ∀ r c, X r c = 1 ∨ X r c = -1 :=
    hpm_kron A B C D hW.entA hW.entB hW.entC hW.entD
  have hpmY : ∀ r c, Y r c = 1 ∨ Y r c = -1 :=
    hpm_kron (-B) A D (-C) (fun i j => neg_pm (hW.entB i j)) hW.entA hW.entD (fun i j => neg_pm (hW.entC i j))
  have hpmZ : ∀ r c, Z r c = 1 ∨ Z r c = -1 :=
    hpm_kron (-C) (-D) A B (fun i j => neg_pm (hW.entC i j)) (fun i j => neg_pm (hW.entD i j)) hW.entA hW.entB
  have hpmW : ∀ r c, W r c = 1 ∨ W r c = -1 :=
    hpm_kron (-D) C (-B) A (fun i j => neg_pm (hW.entD i j)) hW.entC (fun i j => neg_pm (hW.entB i j)) hW.entA
  have hpm_mulR : ∀ (M : Matrix (G × ι) (G × ι) ℤ), (∀ r c, M r c = 1 ∨ M r c = -1) →
      ∀ r c, (M * R) r c = 1 ∨ (M * R) r c = -1 := by
    intro M hM ⟨x, i⟩ ⟨y, j⟩
    have heq : (M * R) (x, i) (y, j) = M (x, i) (-y, j) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (-y)]
      · rw [Finset.sum_eq_single j]
        · simp [R, revM]
        · intro k _ hk; simp [R, Matrix.one_apply, hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro z _ hz
        have : z + y ≠ 0 := fun h => hz (eq_neg_of_add_eq_zero_left h)
        simp [R, revM, this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]; exact hM _ _
  have hpm_Rmul : ∀ (M : Matrix (G × ι) (G × ι) ℤ), (∀ r c, M r c = 1 ∨ M r c = -1) →
      ∀ r c, (R * M) r c = 1 ∨ (R * M) r c = -1 := by
    intro M hM ⟨x, i⟩ ⟨y, j⟩
    have heq : (R * M) (x, i) (y, j) = M (-x, i) (y, j) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (-x)]
      · rw [Finset.sum_eq_single i]
        · simp [R, revM]
        · intro k _ hk; simp [R, Matrix.one_apply, Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro z _ hz
        have : x + z ≠ 0 := fun h => hz (eq_neg_of_add_eq_zero_right h)
        simp [R, revM, this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]; exact hM _ _
  have hent : ∀ r c, block4 B4 r c = 1 ∨ block4 B4 r c = -1 := by
    rintro ⟨p, x⟩ ⟨q, y⟩
    fin_cases p <;> fin_cases q <;> dsimp only [block4, B4]
    · exact hpmX _ _
    · exact hpm_mulR Y hpmY _ _
    · exact hpm_mulR Z hpmZ _ _
    · exact hpm_mulR W hpmW _ _
    · exact neg_pm (hpm_mulR Y hpmY _ _)
    · exact hpmX _ _
    · exact neg_pm (hpm_Rmul W hpmW _ _)
    · exact hpm_Rmul Z hpmZ _ _
    · exact neg_pm (hpm_mulR Z hpmZ _ _)
    · exact hpm_Rmul W hpmW _ _
    · exact hpmX _ _
    · exact neg_pm (hpm_Rmul Y hpmY _ _)
    · exact neg_pm (hpm_mulR W hpmW _ _)
    · exact neg_pm (hpm_Rmul Z hpmZ _ _)
    · exact hpm_Rmul Y hpmY _ _
    · exact hpmX _ _
  have hall_comm : ∀ P ∈ ({A, B, C, D, -A, -B, -C, -D} : Finset (Matrix ι ι ℤ)),
      ∀ Q ∈ ({A, B, C, D, -A, -B, -C, -D} : Finset (Matrix ι ι ℤ)), P * Qᵀ = Q * Pᵀ := by
    intro P hP Q hQ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP hQ
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Matrix.transpose_neg, hW.commAB, hW.commAC, hW.commAD, hW.commBC, hW.commBD, hW.commCD]
  have hsub : ∀ {S₁ S₂ : Finset (Matrix ι ι ℤ)},
      (∀ P ∈ S₁, P ∈ ({A, B, C, D, -A, -B, -C, -D} : Finset _)) →
      (∀ Q ∈ S₂, Q ∈ ({A, B, C, D, -A, -B, -C, -D} : Finset _)) →
      ∀ P ∈ S₁, ∀ Q ∈ S₂, P * Qᵀ = Q * Pᵀ :=
    fun h1 h2 P hP Q hQ => hall_comm P (h1 P hP) Q (h2 Q hQ)
  have hRT : Rᵀ = R := by
    dsimp only [R]; rw [← Matrix.kroneckerMap_transpose, revM_transpose, Matrix.transpose_one]
  have hRR : R * R = 1 := by
    dsimp only [R]; rw [← Matrix.mul_kronecker_mul, revM_mul_self, mul_one]; exact Matrix.one_kronecker_one
  have hdiag_sum : X * Xᵀ + Y * Yᵀ + Z * Zᵀ + W * Wᵀ =
      ((4 * Fintype.card G * Fintype.card ι : ℕ) : ℤ) • (1 : Matrix (G × ι) (G × ι) ℤ) := by
    rw [kron4_quat_gram T1 T2 T3 T4 A B C D hW.commAB hW.commAC hW.commAD hW.commBC hW.commBD hW.commCD,
        tmatrix_gram hT, hW.gram, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
        Matrix.one_kronecker_one]
    congr 1; push_cast; ring
  have hmem : ∀ (M1 M2 M3 M4 : Matrix ι ι ℤ),
      M1 ∈ ({A, B, C, D, -A, -B, -C, -D} : Finset _) →
      M2 ∈ ({A, B, C, D, -A, -B, -C, -D} : Finset _) →
      M3 ∈ ({A, B, C, D, -A, -B, -C, -D} : Finset _) →
      M4 ∈ ({A, B, C, D, -A, -B, -C, -D} : Finset _) →
      ∀ P ∈ ({M1, M2, M3, M4} : Finset _), P ∈ ({A, B, C, D, -A, -B, -C, -D} : Finset _) := by
    intro M1 M2 M3 M4 h1 h2 h3 h4 P hP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl | rfl <;> assumption
  have hSX := hmem A B C D (by simp) (by simp) (by simp) (by simp)
  have hSY := hmem (-B) A D (-C) (by simp) (by simp) (by simp) (by simp)
  have hSZ := hmem (-C) (-D) A B (by simp) (by simp) (by simp) (by simp)
  have hSW := hmem (-D) C (-B) A (by simp) (by simp) (by simp) (by simp)
  refine exists_isHadamard_of_isHadIntCW ⟨hent, ?_⟩ hcard
  rw [hcard]
  exact cw_block4_gram X Y Z W R _ hRT hRR hdiag_sum
    (kron4_conj_comm t1 t2 t3 t4 A B C D A B C D (hsub hSX hSX)).symm
    (kron4_conj_comm t1 t2 t3 t4 (-B) A D (-C) (-B) A D (-C) (hsub hSY hSY)).symm
    (kron4_conj_comm t1 t2 t3 t4 (-C) (-D) A B (-C) (-D) A B (hsub hSZ hSZ)).symm
    (kron4_conj_comm t1 t2 t3 t4 (-D) C (-B) A (-D) C (-B) A (hsub hSW hSW)).symm
    (kron4_rev_comm t1 t2 t3 t4 A B C D (-B) A D (-C) (hsub hSX hSY))
    (kron4_rev_comm t1 t2 t3 t4 A B C D (-C) (-D) A B (hsub hSX hSZ))
    (kron4_rev_comm t1 t2 t3 t4 A B C D (-D) C (-B) A (hsub hSX hSW))
    (kron4_rev_comm t1 t2 t3 t4 (-B) A D (-C) (-C) (-D) A B (hsub hSY hSZ))
    (kron4_rev_comm t1 t2 t3 t4 (-B) A D (-C) (-D) C (-B) A (hsub hSY hSW))
    (kron4_rev_comm t1 t2 t3 t4 (-C) (-D) A B (-D) C (-B) A (hsub hSZ hSW))
    (kron4_conj_comm t1 t2 t3 t4 A B C D (-B) A D (-C) (hsub hSX hSY))
    (kron4_conj_comm t1 t2 t3 t4 A B C D (-C) (-D) A B (hsub hSX hSZ))
    (kron4_conj_comm t1 t2 t3 t4 A B C D (-D) C (-B) A (hsub hSX hSW))
    (kron4_conj_comm t1 t2 t3 t4 (-B) A D (-C) (-C) (-D) A B (hsub hSY hSZ))
    (kron4_conj_comm t1 t2 t3 t4 (-B) A D (-C) (-D) C (-B) A (hsub hSY hSW))
    (kron4_conj_comm t1 t2 t3 t4 (-C) (-D) A B (-D) C (-B) A (hsub hSZ hSW))

end CooperWallis

/-! ### Machine-Checked Certificate of Open `T`-Matrices of Order `127` -/

section TMatrix313

/-- Encoded `T`-matrix quadruple of order `313` (`±(k+1)` gives block `k` with sign `±1`),
invariant under the order-13 multiplier subgroup `⟨103⟩ ≤ (ZMod 313)ˣ`. -/
private def code313Bits : ℕ :=
  0x5465e26448db662461c373558dc5139fa9dacdff554ba8f46194300ec9c09189c112b0c17d1f34b227e2d9d35b9cafe87d8d569f1fccfceab3f29b1cce3068c6532a11c4912c50ca13d89c1a4955e14b260b2cdf8535365a6c66afb789526980f2144784a84bae8d92b3dc13baf6ad1896d8fb01800

private def code313 (n : ℕ) : ℤ :=
  match (code313Bits >>> (3 * n)) &&& 7 with
  | 0 => 1
  | 1 => -1
  | 2 => 2
  | 3 => -2
  | 4 => 3
  | 5 => -3
  | 6 => 4
  | _ => -4

private def decK (k : ℤ) (c : ℤ) : ℤ :=
  if c = k then 1 else if c = -k then -1 else 0

def t1_313 (x : ZMod 313) : ℤ := decK 1 (code313 x.val)
def t2_313 (x : ZMod 313) : ℤ := decK 2 (code313 x.val)
def t3_313 (x : ZMod 313) : ℤ := decK 3 (code313 x.val)
def t4_313 (x : ZMod 313) : ℤ := decK 4 (code313 x.val)

private lemma forall_nat_lt_313 (P : ℕ → Bool)
    (h : (List.range 313).all P = true) (n : ℕ) (hn : n < 313) : P n = true :=
  List.all_eq_true.mp h n (List.mem_range.mpr hn)

set_option maxRecDepth 8192 in
private lemma code313_valid_all :
    (List.range 313).all (fun n =>
      let c := code313 n
      c == 1 || c == -1 || c == 2 || c == -2 || c == 3 || c == -3 || c == 4 || c == -4) = true := by
  decide

set_option maxRecDepth 8192 in
private lemma code313_mul103_all :
    (List.range 313).all (fun n => code313 ((103 * n) % 313) == code313 n) = true := by
  decide

private lemma val_103_313 : (103 : ZMod 313).val = 103 := by decide

private lemma code313_mul103 (x : ZMod 313) :
    code313 ((103 * x : ZMod 313).val) = code313 x.val := by
  rw [ZMod.val_mul, val_103_313]
  exact beq_iff_eq.mp (forall_nat_lt_313 _ code313_mul103_all x.val x.val_lt)

private lemma t1_313_inv (x : ZMod 313) : t1_313 (103 * x) = t1_313 x := by
  simp only [t1_313, code313_mul103]
private lemma t2_313_inv (x : ZMod 313) : t2_313 (103 * x) = t2_313 x := by
  simp only [t2_313, code313_mul103]
private lemma t3_313_inv (x : ZMod 313) : t3_313 (103 * x) = t3_313 x := by
  simp only [t3_313, code313_mul103]
private lemma t4_313_inv (x : ZMod 313) : t4_313 (103 * x) = t4_313 x := by
  simp only [t4_313, code313_mul103]

private lemma pafT_neg {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℤ) (s : G) :
    pafT f (-s) = pafT f s := by
  dsimp only [pafT]
  rw [← Equiv.sum_comp (Equiv.addRight s)]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Equiv.coe_addRight, add_neg_cancel_right, mul_comm]

private lemma pafT_mul103 (f : ZMod 313 → ℤ) (hf : ∀ x, f (103 * x) = f x) (s : ZMod 313) :
    pafT f (103 * s) = pafT f s := by
  dsimp only [pafT]
  let e : ZMod 313 ≃ ZMod 313 :=
    { toFun := fun x => 103 * x
      invFun := fun x => 234 * x
      left_inv := fun x => by
        calc 234 * (103 * x) = (234 * 103 : ZMod 313) * x := by ring
          _ = 1 * x := by congr 1
          _ = x := one_mul x
      right_inv := fun x => by
        calc 103 * (234 * x) = (103 * 234 : ZMod 313) * x := by ring
          _ = 1 * x := by congr 1
          _ = x := one_mul x }
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro x _
  simp only [e, Equiv.coe_fn_mk, ← mul_add, hf]

private lemma pafT4_313_neg (s : ZMod 313) :
    pafT4 t1_313 t2_313 t3_313 t4_313 (-s) = pafT4 t1_313 t2_313 t3_313 t4_313 s := by
  dsimp only [pafT4]
  rw [pafT_neg, pafT_neg, pafT_neg, pafT_neg]

private lemma pafT4_313_mul103 (s : ZMod 313) :
    pafT4 t1_313 t2_313 t3_313 t4_313 (103 * s) = pafT4 t1_313 t2_313 t3_313 t4_313 s := by
  dsimp only [pafT4]
  rw [pafT_mul103 _ t1_313_inv, pafT_mul103 _ t2_313_inv,
      pafT_mul103 _ t3_313_inv, pafT_mul103 _ t4_313_inv]

private lemma pafT4_313_pow103 (k : ℕ) (s : ZMod 313) :
    pafT4 t1_313 t2_313 t3_313 t4_313 ((103 : ZMod 313) ^ k * s) =
      pafT4 t1_313 t2_313 t3_313 t4_313 s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, pafT4_313_mul103, ih]

private def paf4Fast313 (s : ℕ) : ℤ :=
  (List.range 313).foldl (fun acc x =>
    let c1 := code313 x
    let c2 := code313 ((x + s) % 313)
    let term : ℤ := if c1 = c2 then 1 else if c1 = -c2 then -1 else 0
    acc + term) 0

private lemma code313_prod_eq {c1 c2 : ℤ}
    (h1 : c1 = 1 ∨ c1 = -1 ∨ c1 = 2 ∨ c1 = -2 ∨ c1 = 3 ∨ c1 = -3 ∨ c1 = 4 ∨ c1 = -4)
    (h2 : c2 = 1 ∨ c2 = -1 ∨ c2 = 2 ∨ c2 = -2 ∨ c2 = 3 ∨ c2 = -3 ∨ c2 = 4 ∨ c2 = -4) :
    decK 1 c1 * decK 1 c2 + decK 2 c1 * decK 2 c2 + decK 3 c1 * decK 3 c2 + decK 4 c1 * decK 4 c2 =
      if c1 = c2 then 1 else if c1 = -c2 then -1 else 0 := by
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma code313_cases (n : ℕ) (hn : n < 313) :
    code313 n = 1 ∨ code313 n = -1 ∨ code313 n = 2 ∨ code313 n = -2 ∨
    code313 n = 3 ∨ code313 n = -3 ∨ code313 n = 4 ∨ code313 n = -4 := by
  have h := forall_nat_lt_313 _ code313_valid_all n hn
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  tauto

private lemma foldl_add_eq_sum (L : List ℕ) (f : ℕ → ℤ) (a : ℤ) :
    L.foldl (fun acc x => acc + f x) a = a + (L.map f).sum := by
  induction L generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

private lemma finset_sum_range_eq_list_sum (n : ℕ) (f : ℕ → ℤ) :
    ∑ x ∈ Finset.range n, f x = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, ih]

private lemma pafT4_eq_paf4Fast313 (s : ZMod 313) :
    pafT4 t1_313 t2_313 t3_313 t4_313 s = paf4Fast313 s.val := by
  dsimp only [pafT4, pafT, paf4Fast313]
  simp only [← sum_add_distrib]
  rw [foldl_add_eq_sum, zero_add]
  have hsum : (∑ x : ZMod 313, (t1_313 x * t1_313 (x + s) + t2_313 x * t2_313 (x + s) +
      t3_313 x * t3_313 (x + s) + t4_313 x * t4_313 (x + s))) =
      ∑ i : Fin 313, (if code313 i.val = code313 ((i.val + s.val) % 313) then (1 : ℤ)
                      else if code313 i.val = -code313 ((i.val + s.val) % 313) then -1 else 0) := by
    apply Finset.sum_congr rfl
    intro x _
    have hxv : (x + s).val = (x.val + s.val) % 313 := ZMod.val_add x s
    dsimp only [t1_313, t2_313, t3_313, t4_313]
    rw [hxv]
    exact code313_prod_eq (code313_cases x.val x.val_lt) (code313_cases _ (Nat.mod_lt _ (by omega)))
  rw [hsum, Fin.sum_univ_eq_sum_range (fun n =>
    if code313 n = code313 ((n + s.val) % 313) then (1 : ℤ)
    else if code313 n = -code313 ((n + s.val) % 313) then -1 else 0)]
  exact finset_sum_range_eq_list_sum 313 _

private def reps313Nat : List ℕ := [1, 2, 3, 5, 6, 9, 10, 15, 18, 30, 31, 41]

set_option maxRecDepth 8192 in
private lemma reps313_cover_nat :
    (List.range 313).all (fun s =>
      s == 0 || reps313Nat.any (fun r =>
        (List.range 13).any (fun k =>
          let u := (103 ^ k * r) % 313
          s == u || s == (313 - u) % 313))) = true := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
private lemma paf4Fast313_reps_zero :
    reps313Nat.all (fun r => paf4Fast313 r == 0) = true := by
  decide

/-- **Existence of Periodic `T`-Matrices of Order `313`.**
Kernel-checked in Lean 4 using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem isTMatrixSeq_313 : IsTMatrixSeq t1_313 t2_313 t3_313 t4_313 where
  val1 := fun x => by
    dsimp only [t1_313]
    rcases code313_cases x.val x.val_lt with h | h | h | h | h | h | h | h <;> simp [decK, h]
  val2 := fun x => by
    dsimp only [t2_313]
    rcases code313_cases x.val x.val_lt with h | h | h | h | h | h | h | h <;> simp [decK, h]
  val3 := fun x => by
    dsimp only [t3_313]
    rcases code313_cases x.val x.val_lt with h | h | h | h | h | h | h | h <;> simp [decK, h]
  val4 := fun x => by
    dsimp only [t4_313]
    rcases code313_cases x.val x.val_lt with h | h | h | h | h | h | h | h <;> simp [decK, h]
  disj := fun x => by
    dsimp only [t1_313, t2_313, t3_313, t4_313]
    rcases code313_cases x.val x.val_lt with h | h | h | h | h | h | h | h <;> simp [decK, h]
  paf_zero := by
    intro s hs
    have hcov := forall_nat_lt_313 _ reps313_cover_nat s.val s.val_lt
    have hs0 : s.val ≠ 0 := fun h => hs ((ZMod.val_eq_zero s).mp h)
    simp only [Bool.or_eq_true, beq_iff_eq, hs0, false_or, List.any_eq_true] at hcov
    rcases hcov with ⟨r, hr, k, _, hcase⟩
    have hrlt : r < 313 := by
      have : reps313Nat.all (fun x => decide (x < 313)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp this r hr)
    have hr0 : pafT4 t1_313 t2_313 t3_313 t4_313 (r : ZMod 313) = 0 := by
      rw [pafT4_eq_paf4Fast313, ZMod.val_natCast_of_lt hrlt]
      exact beq_iff_eq.mp (List.all_eq_true.mp paf4Fast313_reps_zero r hr)
    have hval_u : ((103 : ZMod 313) ^ k * (r : ZMod 313)).val = (103 ^ k * r) % 313 := by
      have hcast : ((103 ^ k * r : ℕ) : ZMod 313) = (103 : ZMod 313) ^ k * (r : ZMod 313) := by
        push_cast; rfl
      rw [← hcast, ZMod.val_natCast]
    rcases hcase with hpos | hneg
    · have hse : s = (103 : ZMod 313) ^ k * (r : ZMod 313) :=
        ZMod.val_injective 313 (by rw [hpos, hval_u])
      rw [hse, pafT4_313_pow103, hr0]
    · have hse : s = -((103 : ZMod 313) ^ k * (r : ZMod 313)) :=
        ZMod.val_injective 313 (by rw [hneg, ZMod.neg_val', hval_u])
      rw [hse, pafT4_313_neg, pafT4_313_pow103, hr0]

theorem exists_tmatrix_313 :
    ∃ t1 t2 t3 t4 : ZMod 313 → ℤ, IsTMatrixSeq t1 t2 t3 t4 :=
  ⟨t1_313, t2_313, t3_313, t4_313, isTMatrixSeq_313⟩

/-- Every Williamson-type quadruple `WT(w)` combines with our `t = 313` `T`-matrices
to produce a real Hadamard matrix of order `4 * 313 * w`. -/
theorem hadamard_of_wt_mul_313 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B C D : Matrix ι ι ℤ} (hW : IsWilliamsonType A B C D) :
    ∃ H : Matrix (Fin (4 * 313 * Fintype.card ι)) (Fin (4 * 313 * Fintype.card ι)) ℝ,
      Hadamard.IsHadamard H := by
  have h := hadamard_of_cooperWallis isTMatrixSeq_313 hW
  rw [ZMod.card 313] at h
  exact h

/-- Direct instantiation at `w = 1`: real Hadamard matrix of order `1252 = 4 * 313`. -/
theorem hadamard_1252_of_tmatrix_313 :
    ∃ H : Matrix (Fin 1252) (Fin 1252) ℝ, Hadamard.IsHadamard H := by
  let I1 : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ => 1
  have hW : IsWilliamsonType I1 I1 I1 I1 :=
    ⟨by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have h := hadamard_of_wt_mul_313 hW
  have hc : 4 * 313 * Fintype.card (Fin 1) = 1252 := by decide
  rw [hc] at h
  exact h

/-- Direct instantiation at `w = 3` (`WT(3)`): real Hadamard matrix of order `3756 = 4 * 313 * 3`. -/
theorem hadamard_3756_of_tmatrix_313 :
    ∃ H : Matrix (Fin 3756) (Fin 3756) ℝ, Hadamard.IsHadamard H := by
  let J3 : Matrix (Fin 3) (Fin 3) ℤ := fun _ _ => 1
  let B3 : Matrix (Fin 3) (Fin 3) ℤ := fun i j => if i = j then -1 else 1
  have hW : IsWilliamsonType J3 B3 B3 B3 :=
    ⟨by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have h := hadamard_of_wt_mul_313 hW
  have hc : 4 * 313 * Fintype.card (Fin 3) = 3756 := by decide
  rw [hc] at h
  exact h

end TMatrix313

end NeonHad
