import FormalConjectures.Wikipedia.Hadamard

set_option linter.style.moduleDocstring false
set_option linter.unusedSimpArgs false

open Matrix

namespace OMA

/-- Row-orthogonal ±1 matrix on an arbitrary finite index type. -/
def IsHad {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) : Prop :=
  (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)

/-- There is a Hadamard matrix of order `n`. -/
def HadOrder (n : ℕ) : Prop := ∃ M : Matrix (Fin n) (Fin n) ℝ, IsHad M

theorem abs_eq_rpow_half {n : ℕ} {x : ℝ} (h : x ^ 2 = (n : ℝ) ^ n) :
    |x| = (n : ℝ) ^ ((n : ℝ) / 2) := by
  have hy : 0 ≤ (n : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h2 : ((n : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (n : ℝ) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    have : (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = n := by push_cast; ring
    rw [this, Real.rpow_natCast]
  rw [← abs_of_nonneg hy]
  exact (sq_eq_sq_iff_abs_eq_abs _ _).mp (h.trans h2.symm)

/-- `M Mᵀ = n` with ±1 entries gives the upstream determinant form (for the transpose). -/
theorem isHadamard_of_isHad {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (h : IsHad M) :
    Hadamard.IsHadamard Mᵀ := by
  obtain ⟨hent, hmul⟩ := h
  refine ⟨fun i j => ?_, ?_⟩
  · rcases hent j i with h | h <;> simp [h]
  · apply abs_eq_rpow_half
    have hd := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin] at hd
    rw [Matrix.det_transpose, sq]
    exact hd

theorem exists_isHadamard_of_hadOrder {n : ℕ} (h : HadOrder n) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, Hadamard.IsHadamard M :=
  let ⟨M, hM⟩ := h; ⟨Mᵀ, isHadamard_of_isHad hM⟩

/-- The same with the upstream `IsHadamard'` form. -/
theorem isHadamard'_of_isHad {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (h : IsHad M) :
    Hadamard.IsHadamard' Mᵀ := by
  obtain ⟨hent, hmul⟩ := h
  refine ⟨fun i j => ?_, ?_⟩
  · rcases hent j i with h | h <;> simp [h]
  · rw [Matrix.transpose_transpose, hmul, Fintype.card_fin]
    ext i j
    simp [Matrix.one_apply, Matrix.natCast_apply]

/-- Transport along an equivalence of index types. -/
theorem IsHad.reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix ι ι ℝ} (h : IsHad M) (e : κ ≃ ι) : IsHad (M.submatrix e e) := by
  obtain ⟨hent, hmul⟩ := h
  refine ⟨fun i j => hent _ _, ?_⟩
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hmul, Fintype.card_congr e]
  ext i j
  simp [Matrix.one_apply, e.injective.eq_iff]

theorem hadOrder_of_isHad {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (h : IsHad M) {n : ℕ} (hn : Fintype.card ι = n) : HadOrder n :=
  ⟨_, h.reindex (Fintype.equivFinOfCardEq hn).symm⟩

/-- Sylvester / Kronecker product. -/
theorem IsHad.kronecker {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (hA : IsHad A) (hB : IsHad B) :
    IsHad (Matrix.kroneckerMap (· * ·) A B) := by
  obtain ⟨hA1, hA2⟩ := hA
  obtain ⟨hB1, hB2⟩ := hB
  refine ⟨fun i j => ?_, ?_⟩
  · rcases hA1 i.1 j.1 with h | h <;> rcases hB1 i.2 j.2 with h' | h' <;>
      simp [Matrix.kroneckerMap_apply, h, h']
  · rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, hA2, hB2,
      Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul,
      Fintype.card_prod, Nat.cast_mul]

theorem HadOrder.mul {m n : ℕ} (hm : HadOrder m) (hn : HadOrder n) : HadOrder (m * n) := by
  obtain ⟨A, hA⟩ := hm
  obtain ⟨B, hB⟩ := hn
  exact hadOrder_of_isHad (hA.kronecker hB) (by simp)

theorem hadOrder_one : HadOrder 1 :=
  ⟨1, fun i j => by left; rw [Subsingleton.elim i j]; exact Matrix.one_apply_eq j, by simp⟩

theorem hadOrder_two : HadOrder 2 := by
  refine ⟨!![1, 1; 1, -1], ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem hadOrder_two_pow (a : ℕ) : HadOrder (2 ^ a) := by
  induction a with
  | zero => simpa using hadOrder_one
  | succ a ih => rw [pow_succ]; exact ih.mul hadOrder_two

theorem hadOrder_zero : HadOrder 0 :=
  ⟨0, fun i => i.elim0, by ext i; exact i.elim0⟩

/-- **Reduction to odd `k`.** If Hadamard matrices of order `4k` exist for every odd `k`,
the Hadamard conjecture (upstream statement) holds. -/
theorem conjecture_of_odd (h : ∀ k : ℕ, Odd k → HadOrder (4 * k)) :
    type_of% @Hadamard.HadamardConjecture := by
  intro k
  apply exists_isHadamard_of_hadOrder
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact hadOrder_zero
  · obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk.ne'
    have := (hadOrder_two_pow a).mul (h m hm)
    rwa [show 2 ^ a * (4 * m) = 4 * (2 ^ a * m) by ring] at this

end OMA

/-! ## Conference matrices and the two Paley constructions -/

namespace OMA

open Matrix

/-- A conference matrix: zero diagonal, ±1 off the diagonal, `C Cᵀ = (n-1) I`. -/
def IsConf {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℝ) : Prop :=
  (∀ i, C i i = 0) ∧ (∀ i j, i ≠ j → (C i j = 1 ∨ C i j = -1)) ∧
    C * Cᵀ = ((Fintype.card ι : ℝ) - 1) • (1 : Matrix ι ι ℝ)

/-- A skew conference matrix `C` gives the Hadamard matrix `C + 1`. -/
theorem IsConf.isHad_of_skew {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℝ}
    (hC : IsConf C) (hs : Cᵀ = -C) : IsHad (C + 1) := by
  obtain ⟨h0, h1, h2⟩ := hC
  refine ⟨fun i j => ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij; left; simp [h0]
    · rcases h1 i j hij with h | h <;> simp [h, Matrix.one_apply_ne hij]
  · rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, h2, hs]
    simp only [Matrix.mul_one, Matrix.one_mul, sub_smul, one_smul]
    abel

/-- A symmetric conference matrix `C` of order `n` gives a Hadamard matrix of order `2n`. -/
theorem IsConf.isHad_of_symm {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℝ}
    (hC : IsConf C) (hs : Cᵀ = C) :
    IsHad (Matrix.fromBlocks (C + 1) (C - 1) (C - 1) (-C - 1)) := by
  obtain ⟨h0, h1, h2⟩ := hC
  rw [hs] at h2
  refine ⟨?_, ?_⟩
  · have key : ∀ i j, ((C + 1) i j = 1 ∨ (C + 1) i j = -1) ∧
        ((C - 1) i j = 1 ∨ (C - 1) i j = -1) ∧
        ((-C - 1) i j = 1 ∨ (-C - 1) i j = -1) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [h0]
      · rcases h1 i j hij with h | h <;> simp [h, Matrix.one_apply_ne hij]
    rintro (i | i) (j | j)
    · exact (key i j).1
    · exact (key i j).2.1
    · exact (key i j).2.1
    · exact (key i j).2.2
  · rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_neg,
      Matrix.transpose_one, hs]
    have e1 : (C + 1) * (C + 1) + (C - 1) * (C - 1) =
        ((Fintype.card (ι ⊕ ι) : ℕ) : ℝ) • (1 : Matrix ι ι ℝ) := by
      have : (C + 1) * (C + 1) + (C - 1) * (C - 1) = (2 : ℝ) • (C * C) + (2 : ℝ) • 1 := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
          Matrix.one_mul, two_smul]
        abel
      rw [this, h2, Fintype.card_sum]
      push_cast
      module
    have e2 : (C + 1) * (C - 1) + (C - 1) * (-C - 1) = 0 := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul]
      abel
    have e3 : (C - 1) * (C + 1) + (-C - 1) * (C - 1) = 0 := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul]
      abel
    have e4 : (C - 1) * (C - 1) + (-C - 1) * (-C - 1) =
        ((Fintype.card (ι ⊕ ι) : ℕ) : ℝ) • (1 : Matrix ι ι ℝ) := by
      rw [← e1]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul]
      abel
    rw [e1, e2, e3, e4]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]

section Paley

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The real-valued quadratic character. -/
noncomputable def chi (x : F) : ℝ := ((quadraticChar F x : ℤ) : ℝ)

lemma chi_zero : chi (0 : F) = 0 := by simp [chi]

lemma chi_one : chi (1 : F) = 1 := by simp [chi]

lemma chi_mul (a b : F) : chi (a * b) = chi a * chi b := by
  unfold chi; rw [map_mul]; push_cast; rfl

lemma chi_cases {a : F} (ha : a ≠ 0) : chi a = 1 ∨ chi a = -1 := by
  rcases quadraticChar_dichotomy ha with h | h <;> simp [chi, h]

lemma chi_mul_self {a : F} (ha : a ≠ 0) : chi a * chi a = 1 := by
  rcases chi_cases ha with h | h <;> simp [h]

lemma chi_sum (hF : ringChar F ≠ 2) : ∑ a : F, chi a = 0 := by
  have := quadraticChar_sum_zero hF
  have h2 : ((∑ a : F, quadraticChar F a : ℤ) : ℝ) = 0 := by rw [this]; simp
  simpa [chi] using h2

lemma chi_neg_one (hF : ringChar F ≠ 2) :
    chi (-1 : F) = if Fintype.card F % 4 = 3 then -1 else 1 := by
  have h := quadraticChar_neg_one hF
  have hodd := FiniteField.odd_card_of_char_ne_two hF
  have h4 : Fintype.card F % 4 = 1 ∨ Fintype.card F % 4 = 3 := by omega
  rcases h4 with h4 | h4
  · rw [ZMod.χ₄_nat_one_mod_four h4] at h; simp [chi, h, h4]
  · rw [ZMod.χ₄_nat_three_mod_four h4] at h; simp [chi, h, h4]

lemma chi_neg (a : F) : chi (-a) = chi (-1 : F) * chi a := by
  rw [← chi_mul]; simp

/-- Two-level autocorrelation of the quadratic character. -/
lemma chi_corr (hF : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    ∑ y : F, chi (a - y) * chi (b - y) = -1 := by
  have hd0 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have h1 : ∑ y : F, chi (a - y) * chi (b - y) = ∑ z : F, chi z * chi (z + (b - a)) := by
    refine Fintype.sum_equiv (Equiv.subLeft a) _ _ fun y => ?_
    simp only [Equiv.subLeft_apply]
    congr 2; ring
  have h2 : ∀ z : F, chi z * chi (z + (b - a)) =
      if z = 0 then 0 else chi (1 + (b - a) * z⁻¹) := by
    intro z
    by_cases hz : z = 0
    · simp [hz, chi_zero]
    · rw [if_neg hz]
      have : z + (b - a) = z * (1 + (b - a) * z⁻¹) := by field_simp
      rw [this, chi_mul, ← mul_assoc, chi_mul_self hz, one_mul]
  have h3 : ∑ z : F, (if z = 0 then 0 else chi (1 + (b - a) * z⁻¹)) =
      ∑ u : F, (if u = 0 then 0 else chi (1 + (b - a) * u)) := by
    refine Fintype.sum_equiv (Equiv.inv F) _ _ fun z => ?_
    simp [Equiv.inv_apply]
  have h4 : ∀ u : F, (if u = 0 then 0 else chi (1 + (b - a) * u)) =
      chi (1 + (b - a) * u) - (if u = 0 then 1 else 0) := by
    intro u
    by_cases hu : u = 0
    · simp [hu, chi_one]
    · simp [hu]
  have h5 : ∑ u : F, chi (1 + (b - a) * u) = ∑ w : F, chi w := by
    refine Fintype.sum_equiv ((Equiv.mulLeft₀ (b - a) hd0).trans (Equiv.addLeft 1)) _ _ fun u => ?_
    simp
  rw [h1, Finset.sum_congr rfl fun z _ => h2 z, h3, Finset.sum_congr rfl fun u _ => h4 u,
    Finset.sum_sub_distrib, h5, chi_sum hF]
  simp

lemma chi_corr_self (a : F) :
    ∑ y : F, chi (a - y) * chi (a - y) = (Fintype.card F : ℝ) - 1 := by
  have h : ∀ y : F, chi (a - y) * chi (a - y) = 1 - (if y = a then 1 else 0) := by
    intro y
    by_cases hy : y = a
    · simp [hy, chi_zero]
    · rw [chi_mul_self (sub_ne_zero.mpr (Ne.symm hy))]; simp [hy]
  rw [Finset.sum_congr rfl fun y _ => h y, Finset.sum_sub_distrib]
  simp

lemma chi_sum_sub (hF : ringChar F ≠ 2) (a : F) : ∑ z : F, chi (a - z) = 0 := by
  rw [Fintype.sum_equiv (Equiv.subLeft a) (fun z => chi (a - z)) (fun w => chi w)
    (fun z => by simp), chi_sum hF]

/-- The Paley conference matrix of order `q + 1`, indexed by `Option F`. -/
noncomputable def paleyConf : Matrix (Option F) (Option F) ℝ := fun i j =>
  match i, j with
  | none, none => 0
  | none, some _ => 1
  | some _, none => chi (-1 : F)
  | some x, some y => chi (x - y)

theorem paleyConf_transpose :
    (paleyConf (F := F))ᵀ = chi (-1 : F) • paleyConf := by
  have hm : chi (-1 : F) * chi (-1 : F) = 1 := chi_mul_self (by simp)
  ext i j
  rcases i with _ | x <;> rcases j with _ | y
  · simp [paleyConf, Matrix.transpose_apply]
  · simp [paleyConf, Matrix.transpose_apply]
  · simp [paleyConf, Matrix.transpose_apply, hm]
  · simp only [paleyConf, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← chi_neg]; simp

theorem paleyConf_isConf (hF : ringChar F ≠ 2) : IsConf (paleyConf (F := F)) := by
  have hm : chi (-1 : F) * chi (-1 : F) = 1 := chi_mul_self (by simp)
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | x) <;> simp [paleyConf, chi_zero]
  · rintro (_ | x) (_ | y) hij
    · exact absurd rfl hij
    · left; rfl
    · exact chi_cases (by simp)
    · exact chi_cases (sub_ne_zero.mpr (fun h => hij (by rw [h])))
  · ext i j
    rw [Matrix.mul_apply, Fintype.sum_option]
    rcases i with _ | x <;> rcases j with _ | y
    · simp [paleyConf, Matrix.transpose_apply, Fintype.card_option]
    · simp only [paleyConf, Matrix.transpose_apply, zero_mul, one_mul, zero_add]
      simp [chi_sum_sub hF]
    · simp only [paleyConf, Matrix.transpose_apply, mul_zero, mul_one, zero_add]
      simp [chi_sum_sub hF]
    · simp only [paleyConf, Matrix.transpose_apply, hm]
      by_cases hxy : x = y
      · subst hxy
        rw [chi_corr_self]
        simp [Fintype.card_option]
      · rw [chi_corr hF hxy]
        simp [hxy]

/-- **Paley I**: if `q ≡ 3 (mod 4)` is the order of a finite field, order `q + 1` exists. -/
theorem hadOrder_paleyI (hq : Fintype.card F % 4 = 3) : HadOrder (Fintype.card F + 1) := by
  have hF : ringChar F ≠ 2 := by
    intro h; have := FiniteField.even_card_iff_char_two.mp h; omega
  have hneg : chi (-1 : F) = -1 := by rw [chi_neg_one hF]; simp [hq]
  have hs : (paleyConf (F := F))ᵀ = -paleyConf := by
    rw [paleyConf_transpose, hneg]; simp
  exact hadOrder_of_isHad ((paleyConf_isConf hF).isHad_of_skew hs) (by simp)

/-- **Paley II**: if `q ≡ 1 (mod 4)` is the order of a finite field, order `2(q + 1)` exists. -/
theorem hadOrder_paleyII (hq : Fintype.card F % 4 = 1) :
    HadOrder (2 * (Fintype.card F + 1)) := by
  have hF : ringChar F ≠ 2 := by
    intro h; have := FiniteField.even_card_iff_char_two.mp h; omega
  have hneg : chi (-1 : F) = 1 := by rw [chi_neg_one hF]; simp [hq]
  have hs : (paleyConf (F := F))ᵀ = paleyConf := by
    rw [paleyConf_transpose, hneg]; simp
  exact hadOrder_of_isHad ((paleyConf_isConf hF).isHad_of_symm hs)
    (by simp [Fintype.card_sum]; ring)

end Paley

/-- Paley I for prime powers. -/
theorem hadOrder_primePow_add_one {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (h : p ^ n % 4 = 3) :
    HadOrder (p ^ n + 1) := by
  have := Fact.mk hp
  classical
  let _ : Fintype (GaloisField p n) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p n hn
  have := hadOrder_paleyI (F := GaloisField p n) (by rw [hc]; exact h)
  rwa [hc] at this

/-- Paley II for prime powers. -/
theorem hadOrder_two_mul_primePow_add_one {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (h : p ^ n % 4 = 1) : HadOrder (2 * (p ^ n + 1)) := by
  have := Fact.mk hp
  classical
  let _ : Fintype (GaloisField p n) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p n hn
  have := hadOrder_paleyII (F := GaloisField p n) (by rw [hc]; exact h)
  rwa [hc] at this

end OMA

/-! ## The Goethals–Seidel array: four complementary sequences on an abelian group give order `4t` -/

namespace OMA

open Matrix

section Blk4

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Assemble a `4 × 4` array of blocks into one matrix. -/
def blk4 (M : Fin 4 → Fin 4 → Matrix ι ι ℝ) : Matrix (Fin 4 × ι) (Fin 4 × ι) ℝ :=
  fun p q => M p.1 q.1 p.2 q.2

lemma blk4_mul_transpose (M : Fin 4 → Fin 4 → Matrix ι ι ℝ) (c : ℝ)
    (hd : ∀ i, ∑ k, M i k * (M i k)ᵀ = c • (1 : Matrix ι ι ℝ))
    (ho : ∀ i j, i ≠ j → ∑ k, M i k * (M j k)ᵀ = 0) :
    blk4 M * (blk4 M)ᵀ = c • (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) ℝ) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [Matrix.mul_apply, blk4, Matrix.transpose_apply, Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst hij
    have := congrFun (congrFun (hd i) x) y
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply] at this
    rw [this]
    simp [Matrix.one_apply]
  · have := congrFun (congrFun (ho i j hij) x) y
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply] at this
    rw [this]
    simp [Matrix.one_apply, hij]

/-- The Goethals–Seidel array. -/
def gsArr (A B C D R : Matrix ι ι ℝ) : Fin 4 → Fin 4 → Matrix ι ι ℝ :=
  ![![A, B * R, C * R, D * R],
    ![-(B * R), A, Dᵀ * R, -(Cᵀ * R)],
    ![-(C * R), -(Dᵀ * R), A, Bᵀ * R],
    ![-(D * R), Cᵀ * R, -(Bᵀ * R), A]]

/-- Abstract Goethals–Seidel identity: `P` is a transpose-closed commuting family, `R` a symmetric
involution with `R Xᵀ = X R` on the family. -/
theorem gs_abstract (P : Matrix ι ι ℝ → Prop)
    (hPt : ∀ X, P X → P Xᵀ) (comm : ∀ X Y, P X → P Y → X * Y = Y * X)
    (R : Matrix ι ι ℝ) (hR1 : Rᵀ = R) (hR2 : R * R = 1) (hRP : ∀ X, P X → R * Xᵀ = X * R)
    (A B C D : Matrix ι ι ℝ) (pA : P A) (pB : P B) (pC : P C) (pD : P D) (t : ℝ)
    (hsum : A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ = t • (1 : Matrix ι ι ℝ)) :
    blk4 (gsArr A B C D R) * (blk4 (gsArr A B C D R))ᵀ = t • 1 := by
  have pBt := hPt B pB
  have pCt := hPt C pC
  have pDt := hPt D pD
  have sym : ∀ X, P X → (X * R)ᵀ = X * R := fun X hX => by
    rw [Matrix.transpose_mul, hR1, hRP X hX]
  have hRP' : ∀ X, P X → R * X = Xᵀ * R := fun X hX => by
    have := hRP Xᵀ (hPt X hX); rwa [Matrix.transpose_transpose] at this
  have p22 : ∀ X Y, P Y → (X * R) * (Y * R) = X * Yᵀ := fun X Y hY => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, hRP' Y hY, Matrix.mul_assoc, hR2, Matrix.mul_one]
  have p21 : ∀ X, (X * R) * Aᵀ = X * A * R := fun X => by
    rw [Matrix.mul_assoc, hRP A pA, Matrix.mul_assoc]
  have p12 : ∀ Y, A * (Y * R) = A * Y * R := fun Y => (Matrix.mul_assoc _ _ _).symm
  -- oriented commutation rules
  have cBA := comm B A pB pA
  have cCA := comm C A pC pA
  have cDA := comm D A pD pA
  have cBtA := comm Bᵀ A pBt pA
  have cCtA := comm Cᵀ A pCt pA
  have cDtA := comm Dᵀ A pDt pA
  have cDC := comm D C pD pC
  have cDB := comm D B pD pB
  have cCB := comm C B pC pB
  have cDtCt := comm Dᵀ Cᵀ pDt pCt
  have cDtBt := comm Dᵀ Bᵀ pDt pBt
  have cCtBt := comm Cᵀ Bᵀ pCt pBt
  have cDtD := comm Dᵀ D pDt pD
  have cCtC := comm Cᵀ C pCt pC
  have cBtB := comm Bᵀ B pBt pB
  have cCtB := comm Cᵀ B pCt pB
  have cDtB := comm Dᵀ B pDt pB
  have cBtC := comm Bᵀ C pBt pC
  have cDtC := comm Dᵀ C pDt pC
  have cBtD := comm Bᵀ D pBt pD
  have cCtD := comm Cᵀ D pCt pD
  apply blk4_mul_transpose
  · intro i
    fin_cases i <;>
      simp only [gsArr, Fin.sum_univ_four, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg,
        neg_neg, sym B pB, sym C pC, sym D pD, sym Bᵀ pBt, sym Cᵀ pCt, sym Dᵀ pDt,
        p22 _ _ pB, p22 _ _ pC, p22 _ _ pD, p22 _ _ pBt, p22 _ _ pCt, p22 _ _ pDt, p21, p12,
        Matrix.transpose_transpose, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        cDtD, cCtC, cBtB] <;>
      rw [← hsum] <;> abel
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | (simp only [gsArr, Fin.sum_univ_four, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg,
          neg_neg, sym B pB, sym C pC, sym D pD, sym Bᵀ pBt, sym Cᵀ pCt, sym Dᵀ pDt,
          p22 _ _ pB, p22 _ _ pC, p22 _ _ pD, p22 _ _ pBt, p22 _ _ pCt, p22 _ _ pDt, p21, p12,
          Matrix.transpose_transpose, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          cBA, cCA, cDA, cBtA, cCtA, cDtA, cDC, cDB, cCB, cDtCt, cDtBt, cCtBt, cCtB, cDtB, cBtC,
          cDtC, cBtD, cCtD]
         abel)

end Blk4

section Circ

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The permutation matrix of negation (the "back-identity"). -/
def Rm : Matrix G G ℝ := Matrix.of fun x y => if x + y = 0 then 1 else 0

lemma Rm_transpose : (Rm : Matrix G G ℝ)ᵀ = Rm := by
  ext x y; simp [Rm, add_comm]

lemma mul_Rm_apply (X : Matrix G G ℝ) (x z : G) :
    (X * (Rm : Matrix G G ℝ)) x z = X x (-z) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (-z)]
  · simp [Rm]
  · intro y _ hy
    have : y + z ≠ 0 := fun h => hy (eq_neg_of_add_eq_zero_left h)
    simp [Rm, this]
  · simp

lemma Rm_mul_apply (X : Matrix G G ℝ) (x z : G) :
    ((Rm : Matrix G G ℝ) * X) x z = X (-x) z := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (-x)]
  · simp [Rm]
  · intro y _ hy
    have : x + y ≠ 0 := fun h => hy (eq_neg_of_add_eq_zero_right h)
    simp [Rm, this]
  · simp

lemma Rm_mul_Rm : (Rm : Matrix G G ℝ) * Rm = 1 := by
  ext x z
  rw [mul_Rm_apply]
  by_cases h : x = z
  · subst h; simp [Rm]
  · have : x + -z ≠ 0 := fun h' => h (by rw [← sub_eq_add_neg] at h'; exact sub_eq_zero.mp h')
    simp [Rm, this, Matrix.one_apply_ne h]

lemma Rm_mul_circT (v : G → ℝ) :
    (Rm : Matrix G G ℝ) * (circulant v)ᵀ = circulant v * Rm := by
  ext x z
  rw [Rm_mul_apply, mul_Rm_apply, Matrix.transpose_apply, Matrix.circulant_apply,
    Matrix.circulant_apply]
  congr 1; abel

/-- Entries of `circulant a * (circulant a)ᵀ` are periodic autocorrelations. -/
lemma circ_mul_circT_apply (a : G → ℝ) (x z : G) :
    (circulant a * (circulant a)ᵀ) x z = ∑ w, a w * a (w + (z - x)) := by
  rw [Matrix.mul_apply]
  refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y => ?_
  simp only [Matrix.transpose_apply, Matrix.circulant_apply, Equiv.subLeft_apply]
  congr 2; abel

/-- **Goethals–Seidel**: four ±1 functions on a finite abelian group `G` whose periodic
autocorrelations sum to zero at every nonzero shift give a Hadamard matrix of order `4 |G|`. -/
theorem hadOrder_of_gs (a b c d : G → ℝ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
    (hcorr : ∀ s : G, s ≠ 0 →
      ∑ w, (a w * a (w + s) + b w * b (w + s) + c w * c (w + s) + d w * d (w + s)) = 0) :
    HadOrder (4 * Fintype.card G) := by
  have sq : ∀ (f : G → ℝ), (∀ x, f x = 1 ∨ f x = -1) → ∀ x, f x * f x = 1 := fun f hf x => by
    rcases hf x with h | h <;> simp [h]
  have hsum : circulant a * (circulant a)ᵀ + circulant b * (circulant b)ᵀ +
      circulant c * (circulant c)ᵀ + circulant d * (circulant d)ᵀ =
      ((4 * Fintype.card G : ℕ) : ℝ) • (1 : Matrix G G ℝ) := by
    ext x z
    simp only [Matrix.add_apply, circ_mul_circT_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    by_cases hxz : x = z
    · subst hxz
      simp [sq a ha, sq b hb, sq c hc, sq d hd]
      ring
    · rw [hcorr (z - x) (sub_ne_zero.mpr (Ne.symm hxz))]
      simp [Matrix.one_apply_ne hxz]
  have key := gs_abstract (fun X => ∃ v : G → ℝ, X = circulant v)
    (fun X ⟨v, hv⟩ => ⟨fun i => v (-i), by rw [hv, Matrix.transpose_circulant]⟩)
    (fun X Y ⟨v, hv⟩ ⟨w, hw⟩ => by rw [hv, hw, Matrix.circulant_mul_comm])
    Rm Rm_transpose Rm_mul_Rm (fun X ⟨v, hv⟩ => by rw [hv, Rm_mul_circT])
    (circulant a) (circulant b) (circulant c) (circulant d) ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩ ⟨d, rfl⟩
    _ hsum
  refine hadOrder_of_isHad (M := blk4 (gsArr (circulant a) (circulant b) (circulant c)
    (circulant d) Rm)) ⟨?_, ?_⟩ (by simp)
  · have e1 : ∀ (f : G → ℝ), (∀ x, f x = 1 ∨ f x = -1) → ∀ x z,
        (circulant f * (Rm : Matrix G G ℝ)) x z = 1 ∨
        (circulant f * (Rm : Matrix G G ℝ)) x z = -1 := fun f hf x z => by
      rw [mul_Rm_apply, Matrix.circulant_apply]; exact hf _
    have e2 : ∀ (f : G → ℝ), (∀ x, f x = 1 ∨ f x = -1) → ∀ x z,
        ((circulant f)ᵀ * (Rm : Matrix G G ℝ)) x z = 1 ∨
        ((circulant f)ᵀ * (Rm : Matrix G G ℝ)) x z = -1 := fun f hf x z => by
      rw [mul_Rm_apply, Matrix.transpose_apply, Matrix.circulant_apply]; exact hf _
    have neg : ∀ r : ℝ, (r = 1 ∨ r = -1) → (-r = 1 ∨ -r = -1) := fun r hr => by
      rcases hr with h | h <;> simp [h]
    rintro ⟨i, x⟩ ⟨j, z⟩
    fin_cases i <;> fin_cases j <;>
      simp only [blk4, gsArr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.neg_apply] <;>
      first
      | exact ha _
      | exact e1 _ hb _ _
      | exact e1 _ hc _ _
      | exact e1 _ hd _ _
      | exact e2 _ hb _ _
      | exact e2 _ hc _ _
      | exact e2 _ hd _ _
      | exact neg _ (e1 _ hb _ _)
      | exact neg _ (e1 _ hc _ _)
      | exact neg _ (e1 _ hd _ _)
      | exact neg _ (e2 _ hb _ _)
      | exact neg _ (e2 _ hc _ _)
      | exact neg _ (e2 _ hd _ _)
  · rw [key]
    simp [Fintype.card_prod]

end Circ

/-- The four-circulant (Goethals–Seidel / supplementary difference set) hypothesis at length `t`:
four ±1 sequences on `ℤ/t` whose periodic autocorrelations sum to zero at every nonzero shift. -/
def GSQuad (t : ℕ) [NeZero t] : Prop :=
  ∃ a b c d : ZMod t → ℝ,
    (∀ x, a x = 1 ∨ a x = -1) ∧ (∀ x, b x = 1 ∨ b x = -1) ∧
    (∀ x, c x = 1 ∨ c x = -1) ∧ (∀ x, d x = 1 ∨ d x = -1) ∧
    ∀ s : ZMod t, s ≠ 0 →
      ∑ w : ZMod t, (a w * a (w + s) + b w * b (w + s) + c w * c (w + s) + d w * d (w + s)) = 0

theorem hadOrder_of_gsQuad {t : ℕ} [NeZero t] (h : GSQuad t) : HadOrder (4 * t) := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hcorr⟩ := h
  have := hadOrder_of_gs a b c d ha hb hc hd hcorr
  rwa [ZMod.card] at this

/-- **Conditional theorem.** If the four-circulant hypothesis holds for every odd length,
the Hadamard conjecture (upstream statement) holds. -/
theorem conjecture_of_gsQuad (h : ∀ (t : ℕ) [NeZero t], Odd t → GSQuad t) :
    type_of% @Hadamard.HadamardConjecture :=
  conjecture_of_odd fun k hk => by
    have : NeZero k := ⟨by rintro rfl; simp at hk⟩
    exact hadOrder_of_gsQuad (h k hk)

end OMA

/-! ## The "automatic box" lemma: the ±1 condition follows from a parity condition -/

namespace OMA

/-- Arithmetic form of the four-circulant hypothesis: four *odd-integer valued* sequences on `ℤ/t`
whose total periodic autocorrelation is `4t` at shift `0` and `0` elsewhere. No bound on the
entries is imposed. -/
def GSQuadInt (t : ℕ) [NeZero t] : Prop :=
  ∃ a b c d : ZMod t → ℤ,
    (∀ x, Odd (a x)) ∧ (∀ x, Odd (b x)) ∧ (∀ x, Odd (c x)) ∧ (∀ x, Odd (d x)) ∧
    ∀ s : ZMod t,
      ∑ w : ZMod t, (a w * a (w + s) + b w * b (w + s) + c w * c (w + s) + d w * d (w + s)) =
        if s = 0 then 4 * (t : ℤ) else 0

lemma one_le_mul_self_of_odd {n : ℤ} (h : Odd n) : 1 ≤ n * n := by
  have hn : n ≠ 0 := by rintro rfl; simp at h
  have := mul_self_pos.mpr hn
  linarith

/-- Odd entries with the right total autocorrelation are automatically `±1`. -/
theorem gsQuad_of_int {t : ℕ} [NeZero t] (h : GSQuadInt t) : GSQuad t := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hcorr⟩ := h
  have h0 := hcorr 0
  simp only [add_zero, if_true] at h0
  have hsum : ∑ w : ZMod t, (a w * a w + b w * b w + c w * c w + d w * d w - 4) = 0 := by
    rw [Finset.sum_sub_distrib, h0]
    simp [ZMod.card]
    ring
  have hnn : ∀ w ∈ (Finset.univ : Finset (ZMod t)),
      0 ≤ a w * a w + b w * b w + c w * c w + d w * d w - 4 := by
    intro w _
    have := one_le_mul_self_of_odd (ha w)
    have := one_le_mul_self_of_odd (hb w)
    have := one_le_mul_self_of_odd (hc w)
    have := one_le_mul_self_of_odd (hd w)
    linarith
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum
  have unit : ∀ w, (a w * a w = 1 ∧ b w * b w = 1) ∧ (c w * c w = 1 ∧ d w * d w = 1) := by
    intro w
    have e := hz w (Finset.mem_univ w)
    have h1 := one_le_mul_self_of_odd (ha w)
    have h2 := one_le_mul_self_of_odd (hb w)
    have h3 := one_le_mul_self_of_odd (hc w)
    have h4 := one_le_mul_self_of_odd (hd w)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have pm : ∀ n : ℤ, n * n = 1 → ((n : ℝ) = 1 ∨ (n : ℝ) = -1) := by
    intro n hn
    rcases mul_self_eq_one_iff.mp hn with h | h <;> simp [h]
  refine ⟨fun x => (a x : ℝ), fun x => (b x : ℝ), fun x => (c x : ℝ), fun x => (d x : ℝ),
    fun x => pm _ (unit x).1.1, fun x => pm _ (unit x).1.2, fun x => pm _ (unit x).2.1,
    fun x => pm _ (unit x).2.2, ?_⟩
  intro s hs
  have := hcorr s
  rw [if_neg hs] at this
  beta_reduce
  exact_mod_cast this

/-- Sanity check that the hypotheses are satisfiable: length 3 (giving order 12). -/
theorem gsQuadInt_three : GSQuadInt 3 :=
  ⟨fun _ => 1, fun x => if x = 0 then 1 else -1, fun x => if x = 0 then 1 else -1,
    fun x => if x = 0 then 1 else -1, by decide, by decide, by decide, by decide, by decide⟩

theorem gsQuad_three : GSQuad 3 := gsQuad_of_int gsQuadInt_three

theorem hadOrder_twelve : HadOrder 12 := hadOrder_of_gsQuad gsQuad_three

/-- **Conditional theorem, arithmetic form.** -/
theorem conjecture_of_gsQuadInt (h : ∀ (t : ℕ) [NeZero t], Odd t → GSQuadInt t) :
    type_of% @Hadamard.HadamardConjecture :=
  conjecture_of_gsQuad fun t _ ht => gsQuad_of_int (h t ht)

end OMA

/-! ## Packaging: orders reachable by the verified constructions, and the conjecture for `k < 23` -/

namespace OMA

/-- Orders obtained from the verified constructions (Sylvester, Paley I, Paley II, Kronecker
products, and Goethals–Seidel quadruples). -/
inductive Constructible : ℕ → Prop
  | one : Constructible 1
  | two : Constructible 2
  | paleyI {p n : ℕ} : p.Prime → n ≠ 0 → p ^ n % 4 = 3 → Constructible (p ^ n + 1)
  | paleyII {p n : ℕ} : p.Prime → n ≠ 0 → p ^ n % 4 = 1 → Constructible (2 * (p ^ n + 1))
  | mul {m n : ℕ} : Constructible m → Constructible n → Constructible (m * n)
  | gs {t : ℕ} [NeZero t] : GSQuad t → Constructible (4 * t)

theorem Constructible.hadOrder {n : ℕ} (h : Constructible n) : HadOrder n := by
  induction h with
  | one => exact hadOrder_one
  | two => exact hadOrder_two
  | paleyI hp hn h => exact hadOrder_primePow_add_one hp hn h
  | paleyII hp hn h => exact hadOrder_two_mul_primePow_add_one hp hn h
  | mul _ _ ih1 ih2 => exact ih1.mul ih2
  | gs h => exact hadOrder_of_gsQuad h

/-- Every constructible order carries a Hadamard matrix in the upstream sense. -/
theorem Constructible.exists_isHadamard {n : ℕ} (h : Constructible n) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, Hadamard.IsHadamard M :=
  exists_isHadamard_of_hadOrder h.hadOrder

theorem HadOrder.of_eq {m n : ℕ} (h : HadOrder m) (e : m = n) : HadOrder n := e ▸ h

private theorem pI (p n N : ℕ) (hp : p.Prime) (hn : n ≠ 0) (h : p ^ n % 4 = 3) (e : p ^ n + 1 = N) :
    HadOrder N := (hadOrder_primePow_add_one hp hn h).of_eq e

private theorem pII (p n N : ℕ) (hp : p.Prime) (hn : n ≠ 0) (h : p ^ n % 4 = 1)
    (e : 2 * (p ^ n + 1) = N) : HadOrder N := (hadOrder_two_mul_primePow_add_one hp hn h).of_eq e

private theorem dbl (m N : ℕ) (h : HadOrder m) (e : m * 2 = N) : HadOrder N :=
  (h.mul hadOrder_two).of_eq e

/-- **Unconditional**: the Hadamard conjecture (upstream form) for all `k < 23`, i.e. all orders
`4k ≤ 88`, from Sylvester, Paley I and Paley II alone. (`k = 23`, order 92, is the first order
that needs a Williamson/Goethals–Seidel type construction.) -/
theorem hadamard_lt_23 (k : ℕ) (hk : k < 23) :
    ∃ M : Matrix (Fin (4 * k)) (Fin (4 * k)) ℝ, Hadamard.IsHadamard M := by
  apply exists_isHadamard_of_hadOrder
  have h4 : HadOrder 4 := pI 3 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : HadOrder 8 := pI 7 1 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 : HadOrder 12 := pI 11 1 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h20 : HadOrder 20 := pI 19 1 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h28 : HadOrder 28 := pI 3 3 28 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h44 : HadOrder 44 := pI 43 1 44 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  interval_cases k
  · exact hadOrder_zero
  · exact h4
  · exact h8
  · exact h12
  · exact dbl 8 16 h8 (by norm_num)
  · exact h20
  · exact pI 23 1 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact h28
  · exact pI 31 1 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact pII 17 1 36 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact dbl 20 40 h20 (by norm_num)
  · exact h44
  · exact pI 47 1 48 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact pII 5 2 52 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact dbl 28 56 h28 (by norm_num)
  · exact pI 59 1 60 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact dbl 32 64 (pI 31 1 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num)
  · exact pI 67 1 68 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact pI 71 1 72 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact pII 37 1 76 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact pI 79 1 80 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact pI 83 1 84 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact dbl 44 88 h44 (by norm_num)

end OMA

/-! ## A purely ring-theoretic form: one equation in `ℤ[C_t]`, no parity or size condition -/

namespace OMA

/-- `SDS4 t`: four *arbitrary integer* sequences `P Q R S` on `ℤ/t` such that the sum of their periodic
autocorrelations is `t·δ(s) + (K - t)` where `K` is the sum of all their entries. In group-ring
language: `P P* + Q Q* + R R* + S S* = t + (ε(P)+ε(Q)+ε(R)+ε(S) - t)·N` in `ℤ[C_t]`. -/
def SDS4 (t : ℕ) [NeZero t] : Prop :=
  ∃ P Q R S : ZMod t → ℤ, ∀ s : ZMod t,
    ∑ w : ZMod t, (P w * P (w + s) + Q w * Q (w + s) + R w * R (w + s) + S w * S (w + s)) =
      (if s = 0 then (t : ℤ) else 0) + (∑ w : ZMod t, (P w + Q w + R w + S w) - t)

lemma sum_shift {t : ℕ} [NeZero t] (f : ZMod t → ℤ) (s : ZMod t) :
    ∑ w : ZMod t, f (w + s) = ∑ w : ZMod t, f w :=
  Fintype.sum_equiv (Equiv.addRight s) _ _ fun _ => rfl

lemma paf_affine {t : ℕ} [NeZero t] (P : ZMod t → ℤ) (s : ZMod t) :
    ∑ w : ZMod t, (2 * P w - 1) * (2 * P (w + s) - 1) =
      4 * ∑ w : ZMod t, P w * P (w + s) - 4 * ∑ w : ZMod t, P w + t := by
  have h : ∀ w : ZMod t, (2 * P w - 1) * (2 * P (w + s) - 1) =
      4 * (P w * P (w + s)) - 2 * P w - 2 * P (w + s) + 1 := fun w => by ring
  rw [Finset.sum_congr rfl fun w _ => h w]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_shift P s]
  simp [ZMod.card]
  ring

/-- The ring equation alone implies the odd-integer (hence the ±1) four-circulant hypothesis. -/
theorem gsQuadInt_of_sds4 {t : ℕ} [NeZero t] (h : SDS4 t) : GSQuadInt t := by
  obtain ⟨P, Q, R, S, hPQ⟩ := h
  have odd : ∀ n : ℤ, Odd (2 * n - 1) := fun n => ⟨n - 1, by ring⟩
  refine ⟨fun w => 2 * P w - 1, fun w => 2 * Q w - 1, fun w => 2 * R w - 1, fun w => 2 * S w - 1,
    fun _ => odd _, fun _ => odd _, fun _ => odd _, fun _ => odd _, fun s => ?_⟩
  have hs := hPQ s
  simp only [Finset.sum_add_distrib] at hs ⊢
  rw [paf_affine P s, paf_affine Q s, paf_affine R s, paf_affine S s]
  by_cases h0 : s = 0
  · simp only [h0, if_true] at hs ⊢
    linarith
  · simp only [h0, if_false] at hs ⊢
    linarith

/-- Sanity instance of the ring equation at `t = 3`. -/
theorem sds4_three : SDS4 3 :=
  ⟨fun _ => 1, fun x => if x = 0 then 1 else 0, fun x => if x = 0 then 1 else 0,
    fun x => if x = 0 then 1 else 0, by decide⟩

/-- **Conditional theorem, ring form.** If for every odd `t` the single equation `SDS4 t` is solvable in
integer sequences, the Hadamard conjecture (upstream statement) holds. -/
theorem conjecture_of_sds4 (h : ∀ (t : ℕ) [NeZero t], Odd t → SDS4 t) :
    type_of% @Hadamard.HadamardConjecture :=
  conjecture_of_gsQuadInt fun t _ ht => gsQuadInt_of_sds4 (h t ht)

end OMA

/-! ## Partial Hadamard matrices: a ladder of statements weaker than the conjecture -/

namespace OMA

open Matrix

/-- An `r × n` partial Hadamard matrix: `r` pairwise orthogonal ±1 rows of length `n`. -/
def PartialHad (r n : ℕ) : Prop :=
  ∃ M : Matrix (Fin r) (Fin n) ℝ, (∀ i j, M i j = 1 ∨ M i j = -1) ∧
    M * Mᵀ = (n : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ)

theorem partialHad_self_iff {n : ℕ} : PartialHad n n ↔ HadOrder n := by
  constructor
  · rintro ⟨M, h1, h2⟩; exact ⟨M, h1, by simpa using h2⟩
  · rintro ⟨M, h1, h2⟩; exact ⟨M, h1, by simpa using h2⟩

/-- Rows may be dropped. -/
theorem PartialHad.mono {r s n : ℕ} (h : PartialHad r n) (hs : s ≤ r) : PartialHad s n := by
  obtain ⟨M, h1, h2⟩ := h
  refine ⟨M.submatrix (Fin.castLE hs) id, fun i j => h1 _ _, ?_⟩
  ext i j
  have := congrFun (congrFun h2 (Fin.castLE hs i)) (Fin.castLE hs j)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id] at this ⊢
  rw [this]
  simp [Matrix.one_apply]

theorem partialHad_zero_right (r : ℕ) : PartialHad r 0 :=
  ⟨Matrix.of fun _ j => j.elim0, fun _ j => j.elim0, by ext i j; simp [Matrix.mul_apply]⟩

/-- Concatenation: lengths add. -/
theorem PartialHad.add {r n₁ n₂ : ℕ} (h₁ : PartialHad r n₁) (h₂ : PartialHad r n₂) :
    PartialHad r (n₁ + n₂) := by
  obtain ⟨M₁, a1, b1⟩ := h₁
  obtain ⟨M₂, a2, b2⟩ := h₂
  refine ⟨Matrix.of fun i j => Fin.addCases (motive := fun _ => ℝ) (fun j => M₁ i j)
    (fun j => M₂ i j) j, fun i j => ?_, ?_⟩
  · induction j using Fin.addCases with
    | left j => simpa using a1 i j
    | right j => simpa using a2 i j
  · ext i j
    have e1 := congrFun (congrFun b1 i) j
    have e2 := congrFun (congrFun b2 i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply] at e1 e2 ⊢
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    rw [e1, e2]
    simp only [Matrix.smul_apply, smul_eq_mul, Nat.cast_add]
    ring

/-- Append a row to a matrix. -/
def appendRow {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (w : Fin n → ℝ) :
    Matrix (Fin (m + 1)) (Fin n) ℝ :=
  Matrix.of fun i j => Fin.lastCases (motive := fun _ => ℝ) (w j) (fun i' => M i' j) i

@[simp] lemma appendRow_last {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (w : Fin n → ℝ) (j : Fin n) :
    appendRow M w (Fin.last m) j = w j := by simp [appendRow]

@[simp] lemma appendRow_castSucc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (w : Fin n → ℝ)
    (i : Fin m) (j : Fin n) : appendRow M w (Fin.castSucc i) j = M i j := by simp [appendRow]

/-- **Completion of the last row.** An `m × (m+1)` partial Hadamard matrix extends to a Hadamard
matrix of order `m + 1`: the unit normal of the row space automatically has entries `±1/√(m+1)`. -/
theorem hadOrder_of_partialHad_pred {m : ℕ} (h : PartialHad m (m + 1)) : HadOrder (m + 1) := by
  obtain ⟨M, h1, h2⟩ := h
  have h2' : ∀ i k, ∑ j, M i j * M k j = ((m : ℝ) + 1) * (if i = k then 1 else 0) := by
    intro i k
    have := congrFun (congrFun h2 i) k
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  -- a nonzero kernel vector
  obtain ⟨v, hv0, hv⟩ : ∃ v : Fin (m + 1) → ℝ, v ≠ 0 ∧ ∀ i, ∑ j, M i j * v j = 0 := by
    have hdet : (appendRow M 0).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero (Fin.last m) (fun j => by simp)
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    refine ⟨v, hv0, fun i => ?_⟩
    have := congrFun hv (Fin.castSucc i)
    simpa [Matrix.mulVec, dotProduct] using this
  obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hv0
  have hj0' : v j0 ≠ 0 := hj0
  have hs : 0 < ∑ j, v j * v j :=
    lt_of_lt_of_le (mul_self_pos.mpr hj0')
      (Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg (v j))
        (Finset.mem_univ j0))
  have hc2 : Real.sqrt (((m : ℝ) + 1) / ∑ j, v j * v j) * Real.sqrt (((m : ℝ) + 1) / ∑ j, v j * v j) =
      ((m : ℝ) + 1) / ∑ j, v j * v j := Real.mul_self_sqrt (by positivity)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c * c = ((m : ℝ) + 1) / ∑ j, v j * v j := ⟨_, hc2⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin (m + 1) → ℝ, ∀ j, w j = c * v j := ⟨fun j => c * v j, fun _ => rfl⟩
  have hww : ∑ j, w j * w j = (m : ℝ) + 1 := by
    have : ∑ j, w j * w j = c * c * ∑ j, v j * v j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [hw]; ring
    rw [this, hc, div_mul_cancel₀ _ hs.ne']
  have hMw : ∀ i, ∑ j, M i j * w j = 0 := by
    intro i
    have e : ∑ j, M i j * w j = c * ∑ j, M i j * v j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [hw]; ring
    rw [e, hv i, mul_zero]
  have hNN : appendRow M w * (appendRow M w)ᵀ =
      ((m : ℝ) + 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := by
    ext i k
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    induction i using Fin.lastCases with
    | last =>
      induction k using Fin.lastCases with
      | last => simp [hww]
      | cast k =>
        simp only [appendRow_last, appendRow_castSucc]
        rw [Finset.sum_congr rfl fun j _ => mul_comm (w j) (M k j), hMw k]
        have : Fin.last m ≠ Fin.castSucc k := (Fin.castSucc_lt_last k).ne'
        simp [this]
    | cast i =>
      induction k using Fin.lastCases with
      | last =>
        simp only [appendRow_last, appendRow_castSucc]
        rw [hMw i]
        have : Fin.castSucc i ≠ Fin.last m := (Fin.castSucc_lt_last i).ne
        simp [this]
      | cast k =>
        simp only [appendRow_castSucc]
        rw [h2' i k]
        simp [Fin.ext_iff]
  -- columns are orthogonal too
  have hNN' : (appendRow M w)ᵀ * appendRow M w =
      ((m : ℝ) + 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := by
    have hpos : ((m : ℝ) + 1) ≠ 0 := by positivity
    have h3 : (((m : ℝ) + 1)⁻¹ • appendRow M w) * (appendRow M w)ᵀ = 1 := by
      rw [Matrix.smul_mul, hNN, smul_smul, inv_mul_cancel₀ hpos, one_smul]
    have h4 := mul_eq_one_comm.mp h3
    rw [Matrix.mul_smul] at h4
    calc (appendRow M w)ᵀ * appendRow M w
        = ((m : ℝ) + 1) • (((m : ℝ) + 1)⁻¹ • ((appendRow M w)ᵀ * appendRow M w)) := by
          rw [smul_smul, mul_inv_cancel₀ hpos, one_smul]
      _ = ((m : ℝ) + 1) • 1 := by rw [h4]
  have hw1 : ∀ j, w j = 1 ∨ w j = -1 := by
    intro j
    have := congrFun (congrFun hNN' j) j
    rw [Matrix.mul_apply] at this
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at this
    rw [Fin.sum_univ_castSucc] at this
    simp only [appendRow_last, appendRow_castSucc] at this
    have hM : ∑ i : Fin m, M i j * M i j = m := by
      have : ∀ i : Fin m, M i j * M i j = 1 := fun i => by
        rcases h1 i j with h | h <;> simp [h]
      simp [this]
    rw [hM] at this
    have hsq : w j * w j = 1 := by linarith
    exact mul_self_eq_one_iff.mp hsq
  refine ⟨appendRow M w, fun i j => ?_, by simpa using hNN⟩
  induction i using Fin.lastCases with
  | last => simpa using hw1 j
  | cast i => simpa using h1 i j

theorem five_pow_mod_four (j : ℕ) : 5 ^ j % 4 = 1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ, Nat.mul_mod, ih]

/-- **Unconditional**: for every `R`, all sufficiently large orders `4k` carry `R` pairwise
orthogonal ±1 rows. (Sylvester orders `2^a` and Paley II orders `2(5^j+1) = 4·odd` have gcd 4.) -/
theorem partialHad_eventually (R : ℕ) : ∃ K, ∀ k ≥ K, PartialHad R (4 * k) := by
  obtain ⟨K, hK⟩ := Nat.exists_mem_closure_of_ge {n | PartialHad R n}
  have hcl : ∀ m, m ∈ AddSubmonoid.closure {n | PartialHad R n} → PartialHad R m := by
    intro m hm
    induction hm using AddSubmonoid.closure_induction with
    | mem x hx => exact hx
    | zero => exact partialHad_zero_right R
    | add x y _ _ hx hy => exact hx.add hy
  have hA : PartialHad R (2 ^ (R + 2)) :=
    (partialHad_self_iff.mpr (hadOrder_two_pow _)).mono
      (by have := Nat.lt_two_pow_self (n := R + 2); omega)
  have hB : PartialHad R (2 * (5 ^ (R + 1) + 1)) :=
    (partialHad_self_iff.mpr (hadOrder_two_mul_primePow_add_one (by norm_num) (by omega)
      (five_pow_mod_four _))).mono
      (by have := Nat.lt_pow_self (n := R + 1) (by norm_num : 1 < 5); omega)
  have hg : Nat.setGcd {n | PartialHad R n} ∣ 4 := by
    have h1 := Nat.setGcd_dvd_of_mem (s := {n | PartialHad R n}) hA
    have h2 := Nat.setGcd_dvd_of_mem (s := {n | PartialHad R n}) hB
    have h3 := Nat.dvd_gcd h1 h2
    have h5 := five_pow_mod_four (R + 1)
    obtain ⟨t, ht, htodd⟩ : ∃ t, 5 ^ (R + 1) + 1 = 2 * t ∧ t % 2 = 1 :=
      ⟨(5 ^ (R + 1) + 1) / 2, by omega, by omega⟩
    have hcop : Nat.Coprime (2 ^ R) t :=
      Nat.Coprime.pow_left R ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))
    have : Nat.gcd (2 ^ (R + 2)) (2 * (5 ^ (R + 1) + 1)) = 4 := by
      rw [ht, show 2 ^ (R + 2) = 4 * 2 ^ R by ring, show 2 * (2 * t) = 4 * t by ring,
        Nat.gcd_mul_left, hcop, mul_one]
    rwa [this] at h3
  exact ⟨K, fun k hk => hcl _ (hK (4 * k) (by omega) (hg.trans (dvd_mul_right 4 k)))⟩

/-- The conjecture is equivalent to "one row short": partial matrices of size `(4k-1) × 4k`. -/
theorem conjecture_of_partialHad (h : ∀ k : ℕ, PartialHad (4 * k + 3) (4 * k + 4)) :
    type_of% @Hadamard.HadamardConjecture := by
  intro k
  apply exists_isHadamard_of_hadOrder
  rcases k with _ | k
  · exact hadOrder_zero
  · have := hadOrder_of_partialHad_pred (m := 4 * k + 3) (h k)
    rwa [show 4 * k + 3 + 1 = 4 * (k + 1) by ring] at this

end OMA

/-! ## The gap is exactly a parity condition; constraints on a counterexample -/

namespace OMA

open Matrix

/-- **No Gram / local obstruction.** For every `k` there is an *integer* matrix of order `4k` with
`M Mᵀ = 4k·I` (Lagrange's four squares in quaternion form). -/
theorem exists_int_gram (k : ℕ) :
    ∃ M : Matrix (Fin (4 * k)) (Fin (4 * k)) ℤ,
      M * Mᵀ = ((4 * k : ℕ) : ℤ) • (1 : Matrix (Fin (4 * k)) (Fin (4 * k)) ℤ) := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares (4 * k)
  have h' : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = 4 * (k : ℤ) := by
    exact_mod_cast h
  let Q : Matrix (Fin 4) (Fin 4) ℤ :=
    !![(a : ℤ), b, c, d; -b, a, -d, c; -c, d, a, -b; -d, -c, b, a]
  have hQ : Q * Qᵀ = ((4 * k : ℕ) : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;>
      first | ring1 | linear_combination h'
  have hN : Matrix.kroneckerMap (· * ·) Q (1 : Matrix (Fin k) (Fin k) ℤ) *
      (Matrix.kroneckerMap (· * ·) Q (1 : Matrix (Fin k) (Fin k) ℤ))ᵀ =
      ((4 * k : ℕ) : ℤ) • (1 : Matrix (Fin 4 × Fin k) (Fin 4 × Fin k) ℤ) := by
    rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, hQ, Matrix.transpose_one,
      Matrix.mul_one, Matrix.smul_kronecker, Matrix.one_kronecker_one]
  refine ⟨(Matrix.kroneckerMap (· * ·) Q (1 : Matrix (Fin k) (Fin k) ℤ)).submatrix
    finProdFinEquiv.symm finProdFinEquiv.symm, ?_⟩
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hN]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    EmbeddingLike.apply_eq_iff_eq]

/-- **The gap is a parity condition.** A Hadamard matrix of order `n` is the same thing as an
integer matrix with `M Mᵀ = n·I` all of whose entries are odd. -/
theorem hadOrder_iff_int_odd {n : ℕ} :
    HadOrder n ↔ ∃ M : Matrix (Fin n) (Fin n) ℤ, (∀ i j, Odd (M i j)) ∧
      M * Mᵀ = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  classical
  constructor
  · rintro ⟨M, h1, h2⟩
    have hc : ∀ i j, (if M i j = 1 then (1 : ℝ) else -1) = M i j := by
      intro i j
      rcases h1 i j with h | h
      · simp [h]
      · rw [h]; norm_num
    refine ⟨Matrix.of fun i j => if M i j = 1 then 1 else -1, fun i j => ?_, ?_⟩
    · show Odd (if M i j = 1 then (1 : ℤ) else -1)
      split_ifs
      · exact odd_one
      · exact ⟨-1, by ring⟩
    · ext i k
      have := congrFun (congrFun h2 i) k
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fintype.card_fin, Matrix.of_apply] at this ⊢
      have key : ((∑ j, (if M i j = 1 then (1 : ℤ) else -1) * (if M k j = 1 then (1 : ℤ) else -1) :
          ℤ) : ℝ) = (((n : ℤ) * (if i = k then (1 : ℤ) else 0) : ℤ) : ℝ) := by
        push_cast
        simp only [hc]
        rw [this]
      exact_mod_cast key
  · rintro ⟨M, hodd, h2⟩
    have hrow : ∀ i, ∑ j, M i j * M i j = n := by
      intro i
      have := congrFun (congrFun h2 i) i
      simpa [Matrix.mul_apply] using this
    have hsq : ∀ i j, M i j * M i j = 1 := by
      intro i
      have hnn : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ M i j * M i j - 1 := fun j _ => by
        have := one_le_mul_self_of_odd (hodd i j); linarith
      have hsum : ∑ j, (M i j * M i j - 1) = 0 := by
        rw [Finset.sum_sub_distrib, hrow i]; simp
      intro j
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum j (Finset.mem_univ j)
      linarith
    refine ⟨Matrix.of fun i j => (M i j : ℝ), fun i j => ?_, ?_⟩
    · rcases mul_self_eq_one_iff.mp (hsq i j) with h | h <;> simp [h]
    · ext i k
      have := congrFun (congrFun h2 i) k
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul] at this
      have h3 := congrArg (Int.cast : ℤ → ℝ) this
      push_cast at h3
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fintype.card_fin, Matrix.of_apply]
      rw [h3]

/-- **Disproof side.** Everything a counterexample `k` (in the upstream sense) must satisfy, as
far as the verified constructions go. -/
theorem counterexample_constraints (k : ℕ)
    (hk : ¬ ∃ M : Matrix (Fin (4 * k)) (Fin (4 * k)) ℝ, Hadamard.IsHadamard M) :
    23 ≤ k ∧
    (∀ p n : ℕ, p.Prime → n ≠ 0 → p ^ n + 1 ≠ 4 * k) ∧
    (∀ p n : ℕ, p.Prime → n ≠ 0 → p ^ n + 1 ≠ 2 * k) ∧
    (∀ a b : ℕ, HadOrder a → HadOrder b → a * b ≠ 4 * k) ∧
    (∀ [NeZero k], ¬ GSQuad k) ∧
    ¬ PartialHad (4 * k - 1) (4 * k) := by
  have hno : ¬ HadOrder (4 * k) := fun h => hk (exists_isHadamard_of_hadOrder h)
  have hk23 : 23 ≤ k := by
    by_contra hlt
    exact hk (hadamard_lt_23 k (by omega))
  refine ⟨hk23, ?_, ?_, ?_, ?_, ?_⟩
  · intro p n hp hn he
    exact hno (he ▸ hadOrder_primePow_add_one hp hn (by omega))
  · intro p n hp hn he
    rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
    · have h1 := hadOrder_primePow_add_one hp hn (by omega)
      have h2 := h1.mul hadOrder_two
      rw [he] at h2
      exact hno (h2.of_eq (by ring))
    · have h1 := hadOrder_two_mul_primePow_add_one hp hn (by omega)
      rw [he] at h1
      exact hno (h1.of_eq (by ring))
  · intro a b ha hb he
    exact hno (he ▸ ha.mul hb)
  · intro _ h
    exact hno (hadOrder_of_gsQuad h)
  · intro h
    have := hadOrder_of_partialHad_pred (m := 4 * k - 1) (by
      rwa [show 4 * k - 1 + 1 = 4 * k by omega])
    rw [show 4 * k - 1 + 1 = 4 * k by omega] at this
    exact hno this

/-- A least counterexample is odd. -/
theorem least_counterexample_odd (k : ℕ) (hk : ¬ HadOrder (4 * k))
    (hmin : ∀ j < k, HadOrder (4 * j)) : Odd k := by
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | h
  · exfalso
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact hk hadOrder_zero
    · have := (hmin j (by omega)).mul hadOrder_two
      exact hk (this.of_eq (by omega))
  · exact h

end OMA

/-! ## Disproof side for a restricted class: multiplier-invariant four-circulant quadruples on `ℤ/599`

Order `2396 = 4·599` is the smallest order for which no Hadamard matrix is currently known. The
standard way to find four-circulant (Goethals–Seidel) quadruples is to look for sequences that are
invariant under a multiplier `x ↦ u x`. We prove that on `ℤ/599` this is impossible unless
`u = ±1`: there is an arithmetic obstruction coming from the row sums. -/

namespace OMA

section Multiplier

variable {p : ℕ} [Fact p.Prime]

/-- A set of nonzero residues that is stable under multiplication by `u ≠ 1` with `u ^ ℓ = 1`
(`ℓ` prime) has cardinality divisible by `ℓ`. -/
theorem multiplier_card_dvd (ℓ : ℕ) [Fact ℓ.Prime] (u : ZMod p) (hu1 : u ≠ 1) (hul : u ^ ℓ = 1)
    (P : ZMod p → Prop) [DecidablePred P] (hP : ∀ x, P x ↔ P (u * x)) (h0 : ¬ P 0) :
    ℓ ∣ (Finset.univ.filter P).card := by
  have hℓ : ℓ ≠ 0 := (Fact.out : ℓ.Prime).ne_zero
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_pow hℓ] at hul
    exact zero_ne_one hul
  let σ : Equiv.Perm (ZMod p) := Equiv.mulLeft₀ u hu0
  have hσ : ∀ x, P (σ x) ↔ P x := fun x => (hP x).symm
  let τ : Equiv.Perm {x // P x} := σ.subtypePerm hσ
  have hτn : ∀ (n : ℕ) (x : {x // P x}), (((τ ^ n) x : {x // P x}) : ZMod p) = u ^ n * x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ, Equiv.Perm.mul_apply, ih]
      show u ^ n * (u * (x : ZMod p)) = u ^ (n + 1) * x
      ring
  have hτ : τ ^ ℓ ^ 1 = 1 := by
    rw [pow_one]
    ext x
    rw [hτn, hul, one_mul]
    rfl
  rw [← Fintype.card_subtype]
  by_contra hnd
  obtain ⟨x, hx⟩ := Equiv.Perm.exists_fixed_point_of_prime hnd hτ
  have hx' : u * (x : ZMod p) = x := congrArg Subtype.val hx
  have hx0 : (x : ZMod p) = 0 := by
    have h1 : (u - 1) * (x : ZMod p) = 0 := by rw [sub_mul, hx', one_mul, sub_self]
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd (sub_eq_zero.mp h) hu1
    · exact h
  exact h0 (hx0 ▸ x.2)

/-- Row sum of a multiplier-invariant ±1 sequence: `∑ a = a 0 + 2ℓ·n - (p - 1)`. -/
theorem multiplier_rowsum (ℓ : ℕ) [Fact ℓ.Prime] (u : ZMod p) (hu1 : u ≠ 1) (hul : u ^ ℓ = 1)
    (a : ZMod p → ℝ) (ha : ∀ x, a x = 1 ∨ a x = -1) (hinv : ∀ x, a (u * x) = a x) :
    ∃ n : ℕ, ∑ x, a x = a 0 + 2 * ((ℓ : ℝ) * n) - ((p : ℝ) - 1) := by
  classical
  obtain ⟨n, hn⟩ := multiplier_card_dvd ℓ u hu1 hul (fun x => x ≠ 0 ∧ a x = 1)
    (fun x => by
      have hu0 : u ≠ 0 := by
        rintro rfl
        rw [zero_pow (Fact.out : ℓ.Prime).ne_zero] at hul
        exact zero_ne_one hul
      simp [hinv, hu0]) (by simp)
  refine ⟨n, ?_⟩
  have h1 : ∑ x, a x = a 0 + ∑ x ∈ Finset.univ.erase (0 : ZMod p), a x :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
  have h2 : ∀ x ∈ Finset.univ.erase (0 : ZMod p),
      a x = 2 * (if (x ≠ 0 ∧ a x = 1) then (1 : ℝ) else 0) - 1 := by
    intro x hx
    have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
    rcases ha x with h | h
    · simp [hx0, h]; norm_num
    · simp [hx0, h]; norm_num
  have h3 : ∑ x ∈ Finset.univ.erase (0 : ZMod p), (if (x ≠ 0 ∧ a x = 1) then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ a x = 1)).card : ℝ) := by
    rw [Finset.sum_boole]
    congr 2
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    tauto
  have h4 : ((Finset.univ.erase (0 : ZMod p)).card : ℝ) = (p : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    push_cast [Nat.cast_sub hp1]
    ring
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_sub_distrib, ← Finset.mul_sum, h3, hn]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, h4]
  push_cast
  ring

end Multiplier

/-- Sum of squares of the row sums of a four-circulant quadruple equals `4t`. -/
theorem gs_rowsum_sq {t : ℕ} [NeZero t] (a b c d : ZMod t → ℝ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
    (hcorr : ∀ s : ZMod t, s ≠ 0 →
      ∑ w : ZMod t, (a w * a (w + s) + b w * b (w + s) + c w * c (w + s) + d w * d (w + s)) = 0) :
    (∑ x, a x) ^ 2 + (∑ x, b x) ^ 2 + (∑ x, c x) ^ 2 + (∑ x, d x) ^ 2 = 4 * (t : ℝ) := by
  have sqsum : ∀ (f : ZMod t → ℝ), (∑ x, f x) ^ 2 = ∑ s, ∑ w, f w * f (w + s) := by
    intro f
    have hcomm : ∑ s, ∑ w, f w * f (w + s) = ∑ w, ∑ s, f w * f (w + s) := Finset.sum_comm
    rw [pow_two, Finset.sum_mul_sum, hcomm]
    refine Finset.sum_congr rfl fun w _ => ?_
    exact (Fintype.sum_equiv (Equiv.addLeft w) (fun s => f w * f (w + s)) (fun v => f w * f v)
      fun s => rfl).symm
  have one : ∀ (f : ZMod t → ℝ), (∀ x, f x = 1 ∨ f x = -1) → ∀ x, f x * f x = 1 := fun f hf x => by
    rcases hf x with h | h <;> simp [h]
  rw [sqsum a, sqsum b, sqsum c, sqsum d, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single (0 : ZMod t)]
  · simp only [add_zero, one a ha, one b hb, one c hc, one d hd, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    ring
  · intro s _ hs
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact hcorr s hs
  · intro h; exact absurd (Finset.mem_univ _) h

instance fact_prime_599 : Fact (Nat.Prime 599) := ⟨by norm_num⟩
instance fact_prime_13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
instance fact_prime_23 : Fact (Nat.Prime 23) := ⟨by norm_num⟩

/-- Arithmetic core: four integers `≡ ±1 (mod 2ℓ)`, `ℓ ∈ {13, 23}`, never have squares summing
to `2396`. -/
theorem no_rowsums_2396 (ℓ : ℤ) (hℓ : ℓ = 13 ∨ ℓ = 23) (t₁ t₂ t₃ t₄ : ℤ)
    (h₁ : ∃ m, t₁ = 1 + 2 * ℓ * m ∨ t₁ = -1 + 2 * ℓ * m)
    (h₂ : ∃ m, t₂ = 1 + 2 * ℓ * m ∨ t₂ = -1 + 2 * ℓ * m)
    (h₃ : ∃ m, t₃ = 1 + 2 * ℓ * m ∨ t₃ = -1 + 2 * ℓ * m)
    (h₄ : ∃ m, t₄ = 1 + 2 * ℓ * m ∨ t₄ = -1 + 2 * ℓ * m) :
    t₁ ^ 2 + t₂ ^ 2 + t₃ ^ 2 + t₄ ^ 2 ≠ 2396 := by
  intro hsum
  have key : ∀ t : ℤ, t ^ 2 ≤ 2396 → (∃ m, t = 1 + 2 * ℓ * m ∨ t = -1 + 2 * ℓ * m) →
      (ℓ = 13 ∧ (t ^ 2 = 1 ∨ t ^ 2 = 625 ∨ t ^ 2 = 729)) ∨
      (ℓ = 23 ∧ (t ^ 2 = 1 ∨ t ^ 2 = 2025 ∨ t ^ 2 = 2209)) := by
    intro t ht ⟨m, hm⟩
    have hlo : -49 < t := by nlinarith
    have hhi : t < 49 := by nlinarith
    rcases hℓ with rfl | rfl
    · left
      refine ⟨rfl, ?_⟩
      have hm' : m = -1 ∨ m = 0 ∨ m = 1 := by omega
      rcases hm' with rfl | rfl | rfl <;> rcases hm with rfl | rfl <;> norm_num
    · right
      refine ⟨rfl, ?_⟩
      have hm' : m = -1 ∨ m = 0 ∨ m = 1 := by omega
      rcases hm' with rfl | rfl | rfl <;> rcases hm with rfl | rfl <;> norm_num
  have b₁ : t₁ ^ 2 ≤ 2396 := by nlinarith [sq_nonneg t₂, sq_nonneg t₃, sq_nonneg t₄]
  have b₂ : t₂ ^ 2 ≤ 2396 := by nlinarith [sq_nonneg t₁, sq_nonneg t₃, sq_nonneg t₄]
  have b₃ : t₃ ^ 2 ≤ 2396 := by nlinarith [sq_nonneg t₁, sq_nonneg t₂, sq_nonneg t₄]
  have b₄ : t₄ ^ 2 ≤ 2396 := by nlinarith [sq_nonneg t₁, sq_nonneg t₂, sq_nonneg t₃]
  have k₁ := key t₁ b₁ h₁
  have k₂ := key t₂ b₂ h₂
  have k₃ := key t₃ b₃ h₃
  have k₄ := key t₄ b₄ h₄
  generalize t₁ ^ 2 = q₁ at *
  generalize t₂ ^ 2 = q₂ at *
  generalize t₃ ^ 2 = q₃ at *
  generalize t₄ ^ 2 = q₄ at *
  omega

/-- **No multiplier-invariant four-circulant quadruple on `ℤ/599`** for a multiplier of order
`13` or `23`. -/
theorem no_gs_599_of_multiplier (ℓ : ℕ) (hℓ : ℓ = 13 ∨ ℓ = 23) (u : ZMod 599) (hu1 : u ≠ 1)
    (hul : u ^ ℓ = 1) (a b c d : ZMod 599 → ℝ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
    (ia : ∀ x, a (u * x) = a x) (ib : ∀ x, b (u * x) = b x)
    (ic : ∀ x, c (u * x) = c x) (id : ∀ x, d (u * x) = d x)
    (hcorr : ∀ s : ZMod 599, s ≠ 0 →
      ∑ w : ZMod 599, (a w * a (w + s) + b w * b (w + s) + c w * c (w + s) + d w * d (w + s)) = 0) :
    False := by
  haveI : Fact ℓ.Prime := by rcases hℓ with rfl | rfl <;> infer_instance
  have hsum := gs_rowsum_sq a b c d ha hb hc hd hcorr
  -- integer form of each row sum
  have int : ∀ (f : ZMod 599 → ℝ), (∀ x, f x = 1 ∨ f x = -1) → (∀ x, f (u * x) = f x) →
      ∃ t : ℤ, (∑ x, f x = (t : ℝ)) ∧
        ∃ m : ℤ, t = 1 + 2 * (ℓ : ℤ) * m ∨ t = -1 + 2 * (ℓ : ℤ) * m := by
    intro f hf hi
    obtain ⟨n, hn⟩ := multiplier_rowsum ℓ u hu1 hul f hf hi
    rcases hℓ with rfl | rfl
    · rcases hf 0 with h0 | h0
      · exact ⟨1 + 2 * 13 * ((n : ℤ) - 23), by rw [hn, h0]; push_cast; ring, _, Or.inl rfl⟩
      · exact ⟨-1 + 2 * 13 * ((n : ℤ) - 23), by rw [hn, h0]; push_cast; ring, _, Or.inr rfl⟩
    · rcases hf 0 with h0 | h0
      · exact ⟨1 + 2 * 23 * ((n : ℤ) - 13), by rw [hn, h0]; push_cast; ring, _, Or.inl rfl⟩
      · exact ⟨-1 + 2 * 23 * ((n : ℤ) - 13), by rw [hn, h0]; push_cast; ring, _, Or.inr rfl⟩
  obtain ⟨t₁, e₁, m₁⟩ := int a ha ia
  obtain ⟨t₂, e₂, m₂⟩ := int b hb ib
  obtain ⟨t₃, e₃, m₃⟩ := int c hc ic
  obtain ⟨t₄, e₄, m₄⟩ := int d hd id
  rw [e₁, e₂, e₃, e₄] at hsum
  have hz : t₁ ^ 2 + t₂ ^ 2 + t₃ ^ 2 + t₄ ^ 2 = 2396 := by
    have : ((t₁ ^ 2 + t₂ ^ 2 + t₃ ^ 2 + t₄ ^ 2 : ℤ) : ℝ) = ((2396 : ℤ) : ℝ) := by
      push_cast; rw [hsum]; norm_num
    exact_mod_cast this
  exact no_rowsums_2396 (ℓ : ℤ) (by rcases hℓ with rfl | rfl <;> simp) t₁ t₂ t₃ t₄ m₁ m₂ m₃ m₄ hz

/-- **Corollary.** A four-circulant quadruple on `ℤ/599` cannot be invariant (all four sequences)
under any multiplier `x ↦ u x` other than `u = ±1`. So the only multiplier compression available
for order `2396` in this family is the reflection `x ↦ -x`. -/
theorem no_gs_599_of_multiplier' (u : ZMod 599) (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hu2 : u ≠ -1)
    (a b c d : ZMod 599 → ℝ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
    (ia : ∀ x, a (u * x) = a x) (ib : ∀ x, b (u * x) = b x)
    (ic : ∀ x, c (u * x) = c x) (id : ∀ x, d (u * x) = d x)
    (hcorr : ∀ s : ZMod 599, s ≠ 0 →
      ∑ w : ZMod 599, (a w * a (w + s) + b w * b (w + s) + c w * c (w + s) + d w * d (w + s)) = 0) :
    False := by
  have hpow : ∀ (f : ZMod 599 → ℝ), (∀ x, f (u * x) = f x) → ∀ (n : ℕ) (x : ZMod 599),
      f (u ^ n * x) = f x := by
    intro f hf n
    induction n with
    | zero => intro x; simp
    | succ n ih => intro x; rw [pow_succ, mul_assoc, ih, hf]
  have h598 : u ^ 598 = 1 := ZMod.pow_card_sub_one_eq_one hu0
  by_cases h46 : u ^ 46 = 1
  · by_cases h26 : u ^ 26 = 1
    · have h20 : u ^ 20 = 1 := by
        have : u ^ 46 = u ^ 26 * u ^ 20 := by ring
        rw [this, h26, one_mul] at h46; exact h46
      have h6 : u ^ 6 = 1 := by
        have : u ^ 26 = u ^ 20 * u ^ 6 := by ring
        rw [this, h20, one_mul] at h26; exact h26
      have h2 : u ^ 2 = 1 := by
        have : u ^ 20 = (u ^ 6) ^ 3 * u ^ 2 := by ring
        rw [this, h6, one_pow, one_mul] at h20; exact h20
      have : (u - 1) * (u + 1) = 0 := by linear_combination h2
      rcases mul_eq_zero.mp this with h | h
      · exact hu1 (sub_eq_zero.mp h)
      · exact hu2 (eq_neg_of_add_eq_zero_left h)
    · exact no_gs_599_of_multiplier 23 (Or.inr rfl) (u ^ 26) h26
        (by rw [← pow_mul]; exact h598) a b c d ha hb hc hd
        (hpow a ia 26) (hpow b ib 26) (hpow c ic 26) (hpow d id 26) hcorr
  · exact no_gs_599_of_multiplier 13 (Or.inl rfl) (u ^ 46) h46
      (by rw [← pow_mul]; exact h598) a b c d ha hb hc hd
      (hpow a ia 46) (hpow b ib 46) (hpow c ic 46) (hpow d id 46) hcorr

end OMA

/-! ## The modular ladder: `m`-modular Hadamard matrices

A ±1 matrix `M` of order `n` is `m`-modular Hadamard if the off-diagonal entries of `M Mᵀ` are
divisible by `m` (Marrero–Butson; Eliahou–Kervaire proved existence for `m = 32` and every order
`4k`). For `m > n` this is the same as being Hadamard, so the conjecture sits at the top of the
ladder `m = 2, 4, 8, …`. We verify the framework, the Goethals–Seidel route for integer sequences,
and the rungs that are elementary. -/

namespace OMA

open Matrix

/-- `m`-modular Hadamard matrix of order `n`. -/
def ModHad (m n : ℕ) : Prop :=
  ∃ M : Matrix (Fin n) (Fin n) ℤ, (∀ i j, M i j = 1 ∨ M i j = -1) ∧
    ∀ i j, i ≠ j → (m : ℤ) ∣ (M * Mᵀ) i j

/-- **Top of the ladder**: an `m`-modular Hadamard matrix of order `n < m` is a Hadamard matrix. -/
theorem hadOrder_of_modHad {m n : ℕ} (h : ModHad m n) (hmn : n < m) : HadOrder n := by
  obtain ⟨M, h1, h2⟩ := h
  rw [hadOrder_iff_int_odd]
  refine ⟨M, fun i j => ?_, ?_⟩
  · rcases h1 i j with h | h <;> rw [h]
    · exact odd_one
    · exact ⟨-1, by ring⟩
  · ext i j
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.mul_apply]
      have : ∀ k, M i k * M i k = 1 := fun k => by
        rcases h1 i k with h | h <;> simp [h]
      simp [Matrix.transpose_apply, this]
    · rw [if_neg hij, mul_zero]
      apply Int.eq_zero_of_abs_lt_dvd (h2 i j hij)
      rw [Matrix.mul_apply]
      calc |∑ k, M i k * Mᵀ k j| ≤ ∑ k, |M i k * Mᵀ k j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ _k : Fin n, (1 : ℤ) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Matrix.transpose_apply]
            rcases h1 i k with h | h <;> rcases h1 j k with h' | h' <;> simp [h, h']
        _ = n := by simp
        _ < m := by exact_mod_cast hmn

theorem ModHad.of_dvd {m m' n : ℕ} (h : ModHad m n) (hd : m' ∣ m) : ModHad m' n := by
  obtain ⟨M, h1, h2⟩ := h
  exact ⟨M, h1, fun i j hij => (Int.natCast_dvd_natCast.mpr hd).trans (h2 i j hij)⟩

/-- The conjecture is the statement that the ladder reaches `m > n` for every order `n = 4k`. -/
theorem conjecture_of_modHad (h : ∀ k : ℕ, ModHad (4 * k + 1) (4 * k)) :
    type_of% @Hadamard.HadamardConjecture := fun k =>
  exists_isHadamard_of_hadOrder (hadOrder_of_modHad (h k) (Nat.lt_succ_self _))

section GenericGS

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Block assembly over a general commutative ring. -/
def blk4' (M : Fin 4 → Fin 4 → Matrix ι ι R) : Matrix (Fin 4 × ι) (Fin 4 × ι) R :=
  fun p q => M p.1 q.1 p.2 q.2

lemma blk4'_mul_transpose_apply (M : Fin 4 → Fin 4 → Matrix ι ι R) (i j : Fin 4) (x y : ι) :
    (blk4' M * (blk4' M)ᵀ) (i, x) (j, y) = (∑ k, M i k * (M j k)ᵀ) x y := by
  simp only [Matrix.mul_apply, blk4', Matrix.transpose_apply, Fintype.sum_prod_type,
    Matrix.sum_apply]

/-- The Goethals–Seidel array over a general commutative ring. -/
def gsArr' (A B C D Rr : Matrix ι ι R) : Fin 4 → Fin 4 → Matrix ι ι R :=
  ![![A, B * Rr, C * Rr, D * Rr],
    ![-(B * Rr), A, Dᵀ * Rr, -(Cᵀ * Rr)],
    ![-(C * Rr), -(Dᵀ * Rr), A, Bᵀ * Rr],
    ![-(D * Rr), Cᵀ * Rr, -(Bᵀ * Rr), A]]

/-- Abstract Goethals–Seidel identity over any commutative ring, with an arbitrary "Gram sum" `S`. -/
theorem gs_abstract_gen (P : Matrix ι ι R → Prop)
    (hPt : ∀ X, P X → P Xᵀ) (comm : ∀ X Y, P X → P Y → X * Y = Y * X)
    (Rr : Matrix ι ι R) (hR1 : Rrᵀ = Rr) (hR2 : Rr * Rr = 1) (hRP : ∀ X, P X → Rr * Xᵀ = X * Rr)
    (A B C D : Matrix ι ι R) (pA : P A) (pB : P B) (pC : P C) (pD : P D) :
    (∀ i, ∑ k, gsArr' A B C D Rr i k * (gsArr' A B C D Rr i k)ᵀ =
      A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ) ∧
    (∀ i j, i ≠ j → ∑ k, gsArr' A B C D Rr i k * (gsArr' A B C D Rr j k)ᵀ = 0) := by
  have pBt := hPt B pB
  have pCt := hPt C pC
  have pDt := hPt D pD
  have sym : ∀ X, P X → (X * Rr)ᵀ = X * Rr := fun X hX => by
    rw [Matrix.transpose_mul, hR1, hRP X hX]
  have hRP' : ∀ X, P X → Rr * X = Xᵀ * Rr := fun X hX => by
    have := hRP Xᵀ (hPt X hX); rwa [Matrix.transpose_transpose] at this
  have p22 : ∀ X Y, P Y → (X * Rr) * (Y * Rr) = X * Yᵀ := fun X Y hY => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Rr, hRP' Y hY, Matrix.mul_assoc, hR2, Matrix.mul_one]
  have p21 : ∀ X, (X * Rr) * Aᵀ = X * A * Rr := fun X => by
    rw [Matrix.mul_assoc, hRP A pA, Matrix.mul_assoc]
  have p12 : ∀ Y, A * (Y * Rr) = A * Y * Rr := fun Y => (Matrix.mul_assoc _ _ _).symm
  have cBA := comm B A pB pA
  have cCA := comm C A pC pA
  have cDA := comm D A pD pA
  have cBtA := comm Bᵀ A pBt pA
  have cCtA := comm Cᵀ A pCt pA
  have cDtA := comm Dᵀ A pDt pA
  have cDC := comm D C pD pC
  have cDB := comm D B pD pB
  have cCB := comm C B pC pB
  have cDtCt := comm Dᵀ Cᵀ pDt pCt
  have cDtBt := comm Dᵀ Bᵀ pDt pBt
  have cCtBt := comm Cᵀ Bᵀ pCt pBt
  have cDtD := comm Dᵀ D pDt pD
  have cCtC := comm Cᵀ C pCt pC
  have cBtB := comm Bᵀ B pBt pB
  have cCtB := comm Cᵀ B pCt pB
  have cDtB := comm Dᵀ B pDt pB
  have cBtC := comm Bᵀ C pBt pC
  have cDtC := comm Dᵀ C pDt pC
  have cBtD := comm Bᵀ D pBt pD
  have cCtD := comm Cᵀ D pCt pD
  constructor
  · intro i
    fin_cases i <;>
      simp only [gsArr', Fin.sum_univ_four, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg,
        neg_neg, sym B pB, sym C pC, sym D pD, sym Bᵀ pBt, sym Cᵀ pCt, sym Dᵀ pDt,
        p22 _ _ pB, p22 _ _ pC, p22 _ _ pD, p22 _ _ pBt, p22 _ _ pCt, p22 _ _ pDt, p21, p12,
        Matrix.transpose_transpose, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        cDtD, cCtC, cBtB] <;>
      abel
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | (simp only [gsArr', Fin.sum_univ_four, Matrix.transpose_neg, Matrix.neg_mul,
          Matrix.mul_neg,
          neg_neg, sym B pB, sym C pC, sym D pD, sym Bᵀ pBt, sym Cᵀ pCt, sym Dᵀ pDt,
          p22 _ _ pB, p22 _ _ pC, p22 _ _ pD, p22 _ _ pBt, p22 _ _ pCt, p22 _ _ pDt, p21, p12,
          Matrix.transpose_transpose, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          cBA, cCA, cDA, cBtA, cCtA, cDtA, cDC, cDB, cCB, cDtCt, cDtBt, cCtBt, cCtB, cDtB, cBtC,
          cDtC, cBtD, cCtD]
         abel)

end GenericGS

section GenericCirc

variable {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Back-identity over a general ring. -/
def Rm' : Matrix G G R := Matrix.of fun x y => if x + y = 0 then 1 else 0

lemma Rm'_transpose : (Rm' : Matrix G G R)ᵀ = Rm' := by
  ext x y; simp [Rm', add_comm]

lemma mul_Rm'_apply (X : Matrix G G R) (x z : G) :
    (X * (Rm' : Matrix G G R)) x z = X x (-z) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (-z)]
  · simp [Rm']
  · intro y _ hy
    have : y + z ≠ 0 := fun h => hy (eq_neg_of_add_eq_zero_left h)
    simp [Rm', this]
  · simp

lemma Rm'_mul_apply (X : Matrix G G R) (x z : G) :
    ((Rm' : Matrix G G R) * X) x z = X (-x) z := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (-x)]
  · simp [Rm']
  · intro y _ hy
    have : x + y ≠ 0 := fun h => hy (eq_neg_of_add_eq_zero_right h)
    simp [Rm', this]
  · simp

lemma Rm'_mul_Rm' : (Rm' : Matrix G G R) * Rm' = 1 := by
  ext x z
  rw [mul_Rm'_apply]
  by_cases h : x = z
  · subst h; simp [Rm']
  · have : x + -z ≠ 0 := fun h' => h (by rw [← sub_eq_add_neg] at h'; exact sub_eq_zero.mp h')
    simp [Rm', this, Matrix.one_apply_ne h]

lemma Rm'_mul_circT (v : G → R) :
    (Rm' : Matrix G G R) * (circulant v)ᵀ = circulant v * Rm' := by
  ext x z
  rw [Rm'_mul_apply, mul_Rm'_apply, Matrix.transpose_apply, Matrix.circulant_apply,
    Matrix.circulant_apply]
  congr 1; abel

lemma circ_mul_circT_apply' (a : G → R) (x z : G) :
    (circulant a * (circulant a)ᵀ) x z = ∑ w, a w * a (w + (z - x)) := by
  rw [Matrix.mul_apply]
  refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y => ?_
  simp only [Matrix.transpose_apply, Matrix.circulant_apply, Equiv.subLeft_apply]
  congr 2; abel

/-- The Goethals–Seidel matrix of four sequences over any commutative ring. -/
def gsMat (a b c d : G → R) : Matrix (Fin 4 × G) (Fin 4 × G) R :=
  blk4' (gsArr' (circulant a) (circulant b) (circulant c) (circulant d) Rm')

/-- Gram matrix of the Goethals–Seidel matrix: block diagonal, with the total periodic
autocorrelation in the blocks. Valid over every commutative ring. -/
theorem gsMat_gram (a b c d : G → R) (i j : Fin 4) (x y : G) :
    (gsMat a b c d * (gsMat a b c d)ᵀ) (i, x) (j, y) =
      if i = j then ∑ w, (a w * a (w + (y - x)) + b w * b (w + (y - x)) +
        c w * c (w + (y - x)) + d w * d (w + (y - x))) else 0 := by
  have key := gs_abstract_gen (R := R) (fun X => ∃ v : G → R, X = circulant v)
    (fun X ⟨v, hv⟩ => ⟨fun i => v (-i), by rw [hv, Matrix.transpose_circulant]⟩)
    (fun X Y ⟨v, hv⟩ ⟨w, hw⟩ => by rw [hv, hw, Matrix.circulant_mul_comm])
    Rm' Rm'_transpose Rm'_mul_Rm' (fun X ⟨v, hv⟩ => by rw [hv, Rm'_mul_circT])
    (circulant a) (circulant b) (circulant c) (circulant d) ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩ ⟨d, rfl⟩
  rw [gsMat, blk4'_mul_transpose_apply]
  by_cases hij : i = j
  · subst hij
    rw [key.1 i, if_pos rfl]
    simp only [Matrix.add_apply, circ_mul_circT_apply']
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  · rw [key.2 i j hij, if_neg hij]; rfl

lemma gsMat_entry (a b c d : G → ℤ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1) (p q : Fin 4 × G) :
    gsMat a b c d p q = 1 ∨ gsMat a b c d p q = -1 := by
  have e1 : ∀ (f : G → ℤ), (∀ x, f x = 1 ∨ f x = -1) → ∀ x z,
      (circulant f * (Rm' : Matrix G G ℤ)) x z = 1 ∨
      (circulant f * (Rm' : Matrix G G ℤ)) x z = -1 := fun f hf x z => by
    rw [mul_Rm'_apply, Matrix.circulant_apply]; exact hf _
  have e2 : ∀ (f : G → ℤ), (∀ x, f x = 1 ∨ f x = -1) → ∀ x z,
      ((circulant f)ᵀ * (Rm' : Matrix G G ℤ)) x z = 1 ∨
      ((circulant f)ᵀ * (Rm' : Matrix G G ℤ)) x z = -1 := fun f hf x z => by
    rw [mul_Rm'_apply, Matrix.transpose_apply, Matrix.circulant_apply]; exact hf _
  have neg : ∀ r : ℤ, (r = 1 ∨ r = -1) → (-r = 1 ∨ -r = -1) := fun r hr => by
    rcases hr with h | h <;> simp [h]
  obtain ⟨i, x⟩ := p
  obtain ⟨j, z⟩ := q
  fin_cases i <;> fin_cases j <;>
    simp only [gsMat, blk4', gsArr', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.neg_apply] <;>
    first
    | exact ha _
    | exact e1 _ hb _ _
    | exact e1 _ hc _ _
    | exact e1 _ hd _ _
    | exact e2 _ hb _ _
    | exact e2 _ hc _ _
    | exact e2 _ hd _ _
    | exact neg _ (e1 _ hb _ _)
    | exact neg _ (e1 _ hc _ _)
    | exact neg _ (e1 _ hd _ _)
    | exact neg _ (e2 _ hb _ _)
    | exact neg _ (e2 _ hc _ _)
    | exact neg _ (e2 _ hd _ _)

end GenericCirc

/-- Reindexing of modular Hadamard matrices from an arbitrary finite index type. -/
theorem modHad_of_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] {m n : ℕ}
    (M : Matrix ι ι ℤ) (h1 : ∀ i j, M i j = 1 ∨ M i j = -1)
    (h2 : ∀ i j, i ≠ j → (m : ℤ) ∣ (M * Mᵀ) i j) (hn : Fintype.card ι = n) : ModHad m n := by
  let e := (Fintype.equivFinOfCardEq hn).symm
  refine ⟨M.submatrix e e, fun i j => h1 _ _, fun i j hij => ?_⟩
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_apply]
  exact h2 _ _ (fun h => hij (e.injective h))

/-- **Goethals–Seidel, modular form.** Four ±1 integer sequences on `ℤ/t` whose total periodic
autocorrelation is divisible by `m` at every nonzero shift give an `m`-modular Hadamard matrix
of order `4t`. -/
theorem modHad_of_gs {t : ℕ} [NeZero t] (m : ℕ) (a b c d : ZMod t → ℤ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
    (hcorr : ∀ s : ZMod t, s ≠ 0 → (m : ℤ) ∣
      ∑ w : ZMod t, (a w * a (w + s) + b w * b (w + s) + c w * c (w + s) + d w * d (w + s))) :
    ModHad m (4 * t) := by
  refine modHad_of_matrix (gsMat a b c d) (gsMat_entry a b c d ha hb hc hd) ?_
    (by simp [Fintype.card_prod, ZMod.card])
  rintro ⟨i, x⟩ ⟨j, y⟩ hij
  rw [gsMat_gram]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl]
    exact hcorr (y - x) (fun h0 => hij (by rw [sub_eq_zero.mp h0]))
  · rw [if_neg h]; exact dvd_zero _

/-- Periodic autocorrelation of the sequence with a single `-1`. -/
lemma paf_delta {t : ℕ} [NeZero t] (s : ZMod t) (hs : s ≠ 0) :
    ∑ w : ZMod t, (if w = 0 then (-1 : ℤ) else 1) * (if w + s = 0 then (-1 : ℤ) else 1) =
      (t : ℤ) - 4 := by
  have h : ∀ w : ZMod t, (if w = 0 then (-1 : ℤ) else 1) * (if w + s = 0 then (-1 : ℤ) else 1) =
      1 - 2 * (if w = 0 then 1 else 0) - 2 * (if w = -s then 1 else 0) := by
    intro w
    by_cases h0 : w = 0
    · subst h0
      simp [hs]
    · by_cases h1 : w + s = 0
      · have h2 : w = -s := eq_neg_of_add_eq_zero_left h1
        subst h2
        simp [hs]
      · have h2 : w ≠ -s := fun h => h1 (by rw [h]; simp)
        simp [h0, h1, h2]
  rw [Finset.sum_congr rfl fun w _ => h w, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  simp [ZMod.card]
  ring

/-- **Elementary rungs.** If `t ≡ 1` or `t ≡ 3 (mod 2^j)` there is a `2^(j+2)`-modular Hadamard
matrix of order `4t` (three or one constant sequences, the others with a single `-1`). -/
theorem modHad_of_mod_two_pow {t : ℕ} [NeZero t] (j : ℕ)
    (h : t % 2 ^ j = 1 % 2 ^ j ∨ t % 2 ^ j = 3 % 2 ^ j) : ModHad (2 ^ (j + 2)) (4 * t) := by
  have hδ : ∀ x : ZMod t, (if x = 0 then (-1 : ℤ) else 1) = 1 ∨
      (if x = 0 then (-1 : ℤ) else 1) = -1 := fun x => by split_ifs <;> simp
  have h1 : ∀ x : ZMod t, (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := fun _ => Or.inl rfl
  rcases h with h | h
  · refine modHad_of_gs (2 ^ (j + 2)) (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (fun x => if x = 0 then -1 else 1) h1 h1 h1 hδ fun s hs => ?_
    simp only [Finset.sum_add_distrib, paf_delta s hs]
    simp only [mul_one, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hd : (2 ^ j : ℤ) ∣ (t : ℤ) - 1 := by
      have := (Nat.modEq_iff_dvd (n := 2 ^ j) (a := 1) (b := t)).mp h.symm
      simpa using this
    obtain ⟨q, hq⟩ := hd
    exact ⟨q, by push_cast; rw [pow_add]; linear_combination 4 * hq⟩
  · refine modHad_of_gs (2 ^ (j + 2)) (fun _ => 1) (fun x => if x = 0 then -1 else 1)
      (fun x => if x = 0 then -1 else 1) (fun x => if x = 0 then -1 else 1) h1 hδ hδ hδ
      fun s hs => ?_
    simp only [Finset.sum_add_distrib, paf_delta s hs]
    simp only [mul_one, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hd : (2 ^ j : ℤ) ∣ (t : ℤ) - 3 := by
      have := (Nat.modEq_iff_dvd (n := 2 ^ j) (a := 3) (b := t)).mp h.symm
      simpa using this
    obtain ⟨q, hq⟩ := hd
    exact ⟨q, by push_cast; rw [pow_add]; linear_combination 4 * hq⟩

/-- Doubling: Kronecker product with the order-2 matrix doubles both order and modulus. -/
theorem ModHad.double {m n : ℕ} (h : ModHad m n) : ModHad (2 * m) (n * 2) := by
  obtain ⟨M, h1, h2⟩ := h
  let F : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, -1]
  have hF : F * Fᵀ = (2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [F, Matrix.mul_apply, Fin.sum_univ_two]
  have hFe : ∀ i j, F i j = 1 ∨ F i j = -1 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [F]
  refine modHad_of_matrix (Matrix.kroneckerMap (· * ·) M F) (fun p q => ?_) ?_ (by simp)
  · rcases h1 p.1 q.1 with h | h <;> rcases hFe p.2 q.2 with h' | h' <;>
      simp [Matrix.kroneckerMap_apply, h, h']
  · rintro ⟨i, x⟩ ⟨j, y⟩ hij
    rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, hF]
    simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy
      have hne : i ≠ j := fun h => hij (by rw [h])
      obtain ⟨q, hq⟩ := h2 i j hne
      exact ⟨q, by rw [hq]; simp; ring⟩
    · simp [hxy]

/-- **Unconditional rung**: 16-modular Hadamard matrices exist for every order `4k`. -/
theorem modHad_sixteen (k : ℕ) : ModHad 16 (4 * k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨0, fun i => i.elim0, fun i => i.elim0⟩
  · obtain ⟨e, t, ht, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk.ne'
    haveI : NeZero t := ⟨by rintro rfl; simp at ht⟩
    have base : ModHad 16 (4 * t) := by
      have h4 : t % 4 = 1 ∨ t % 4 = 3 := by
        obtain ⟨r, hr⟩ := ht; omega
      exact modHad_of_mod_two_pow (t := t) 2 (by simpa using h4)
    have step : ∀ e : ℕ, ModHad 16 (4 * t * 2 ^ e) := by
      intro e
      induction e with
      | zero => simpa using base
      | succ e ih =>
        have := ih.double.of_dvd (m' := 16) (by norm_num)
        rwa [show 4 * t * 2 ^ e * 2 = 4 * t * 2 ^ (e + 1) by ring] at this
    have := step e
    rwa [show 4 * t * 2 ^ e = 4 * (2 ^ e * t) by ring] at this

end OMA

/-! ## A multiplication theorem (Cooper–Wallis type): T-sequences × symmetric Williamson sequences

`x : G → ℤ⁴` takes values in the signed unit vectors (four disjoint `0,±1` sequences covering `G`),
`y : H → ℤ⁴` takes values in `{±1}⁴` and is symmetric. If both have vanishing total periodic
autocorrelation, the quaternion product `ξ(g,h) = x_g · y_h` is a Goethals–Seidel quadruple on
`G × H`, hence a Hadamard matrix of order `4·|G|·|H|`. The proof is the polarisation identity for
the quaternion norm plus the symmetry of `y`; no commutativity of quaternions is used. -/

namespace OMA

/-- Quaternion multiplication on coordinate vectors. -/
def qmul (x y : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3,
    x 0 * y 1 + x 1 * y 0 + x 2 * y 3 - x 3 * y 2,
    x 0 * y 2 - x 1 * y 3 + x 2 * y 0 + x 3 * y 1,
    x 0 * y 3 + x 1 * y 2 - x 2 * y 1 + x 3 * y 0]

/-- Euclidean inner product on `ℤ⁴`. -/
def dot4 (x y : Fin 4 → ℤ) : ℤ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3

/-- Polarised norm identity: `⟨xy, x'y'⟩ + ⟨xy', x'y⟩ = 2⟨x,x'⟩⟨y,y'⟩`. -/
theorem qmul_polar (x x' y y' : Fin 4 → ℤ) :
    dot4 (qmul x y) (qmul x' y') + dot4 (qmul x y') (qmul x' y) = 2 * (dot4 x x' * dot4 y y') := by
  simp only [dot4, qmul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

section Product

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

/-- **Product principle.** For a symmetric `y`, the autocorrelation of `ξ(g,h) = x_g·y_h` is the
product of the autocorrelations of `x` and `y`. -/
theorem product_autocorr (x : G → Fin 4 → ℤ) (y : H → Fin 4 → ℤ) (hsym : ∀ h, y (-h) = y h)
    (s : G) (s' : H) :
    ∑ g, ∑ h, dot4 (qmul (x g) (y h)) (qmul (x (g + s)) (y (h + s'))) =
      (∑ g, dot4 (x g) (x (g + s))) * (∑ h, dot4 (y h) (y (h + s'))) := by
  have hswap : ∀ g, ∑ h, dot4 (qmul (x g) (y (h + s'))) (qmul (x (g + s)) (y h)) =
      ∑ h, dot4 (qmul (x g) (y h)) (qmul (x (g + s)) (y (h + s'))) := by
    intro g
    refine Fintype.sum_equiv ((Equiv.addRight s').trans (Equiv.neg H)) _ _ fun h => ?_
    simp only [Equiv.trans_apply, Equiv.coe_addRight, Equiv.neg_apply]
    rw [hsym (h + s'), show -(h + s') + s' = -h by abel, hsym h]
  have hpol : ∑ g, ∑ h, (dot4 (qmul (x g) (y h)) (qmul (x (g + s)) (y (h + s'))) +
      dot4 (qmul (x g) (y (h + s'))) (qmul (x (g + s)) (y h))) =
      2 * ((∑ g, dot4 (x g) (x (g + s))) * (∑ h, dot4 (y h) (y (h + s')))) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    exact qmul_polar _ _ _ _
  simp only [Finset.sum_add_distrib] at hpol
  rw [Finset.sum_congr rfl fun g _ => hswap g] at hpol
  linarith

end Product

/-- Signed unit vectors times `±1` vectors are `±1` vectors. -/
theorem qmul_flat (x y : Fin 4 → ℤ)
    (hx : ∃ i, x = Pi.single i 1 ∨ x = Pi.single i (-1))
    (hy : ∀ k, y k = 1 ∨ y k = -1) (k : Fin 4) : qmul x y k = 1 ∨ qmul x y k = -1 := by
  obtain ⟨i, hi⟩ := hx
  have h0 := hy 0
  have h1 := hy 1
  have h2 := hy 2
  have h3 := hy 3
  rcases hi with rfl | rfl <;> fin_cases i <;> fin_cases k <;>
    simp [qmul, Pi.single_apply] <;> first | assumption | omega

/-- **T-sequences × symmetric Williamson sequences ⟹ Hadamard matrix of order `4|G||H|`.** -/
theorem hadOrder_of_T_mul_W {G H : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup H] [Fintype H] [DecidableEq H]
    (x : G → Fin 4 → ℤ) (y : H → Fin 4 → ℤ)
    (hx : ∀ g, ∃ i, x g = Pi.single i 1 ∨ x g = Pi.single i (-1))
    (hy : ∀ h k, y h k = 1 ∨ y h k = -1) (hsym : ∀ h, y (-h) = y h)
    (hxT : ∀ s : G, s ≠ 0 → ∑ g, dot4 (x g) (x (g + s)) = 0)
    (hyW : ∀ s : H, s ≠ 0 → ∑ h, dot4 (y h) (y (h + s)) = 0) :
    HadOrder (4 * (Fintype.card G * Fintype.card H)) := by
  have hflat : ∀ (p : G × H) (k : Fin 4),
      ((qmul (x p.1) (y p.2) k : ℤ) : ℝ) = 1 ∨ ((qmul (x p.1) (y p.2) k : ℤ) : ℝ) = -1 := by
    intro p k
    rcases qmul_flat (x p.1) (y p.2) (hx p.1) (hy p.2) k with h | h <;> simp [h]
  have key := hadOrder_of_gs (G := G × H)
    (fun p => ((qmul (x p.1) (y p.2) 0 : ℤ) : ℝ)) (fun p => ((qmul (x p.1) (y p.2) 1 : ℤ) : ℝ))
    (fun p => ((qmul (x p.1) (y p.2) 2 : ℤ) : ℝ)) (fun p => ((qmul (x p.1) (y p.2) 3 : ℤ) : ℝ))
    (fun p => hflat p 0) (fun p => hflat p 1) (fun p => hflat p 2) (fun p => hflat p 3) ?_
  · simpa [Fintype.card_prod] using key
  · rintro ⟨s, s'⟩ hs
    have hprod := product_autocorr x y hsym s s'
    have hzero : (∑ g, dot4 (x g) (x (g + s))) * (∑ h, dot4 (y h) (y (h + s'))) = 0 := by
      by_cases h0 : s = 0
      · have : s' ≠ 0 := fun h => hs (by rw [h0, h]; rfl)
        rw [hyW s' this, mul_zero]
      · rw [hxT s h0, zero_mul]
    rw [hzero] at hprod
    rw [Fintype.sum_prod_type]
    have hcast : ((∑ g, ∑ h, dot4 (qmul (x g) (y h)) (qmul (x (g + s)) (y (h + s'))) : ℤ) : ℝ) = 0 := by
      rw [hprod]; simp
    rw [← hcast]
    push_cast
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
    simp only [dot4, Prod.mk_add_mk]
    push_cast
    ring

/-- Sanity instance: T-sequences of length 3 (the three unit vectors) times the Williamson
sequences of length 3 give order 36. -/
theorem hadOrder_thirtysix : HadOrder 36 := by
  have h := hadOrder_of_T_mul_W (G := ZMod 3) (H := ZMod 3)
    (fun g => Pi.single (⟨g.val, by have := ZMod.val_lt g; omega⟩ : Fin 4) 1)
    (fun h => if h = 0 then ![1, 1, 1, 1] else ![1, -1, -1, -1])
    (fun g => ⟨_, Or.inl rfl⟩) (by decide) (by decide) (by decide) (by decide)
  simpa [ZMod.card] using h

end OMA

/-! ## T-matrices with a twisted multiplier: certificate with one shift per class

`tPaf_of_twist`: if `b (u x) (q i) = b x i` for a permutation `q` of the four coordinates and the total
autocorrelation vanishes on one shift per class modulo `⟨u, −1⟩`, it vanishes at every nonzero shift.
Instances found by `py/t_tw3.py` (INSIGHTS N46). -/

namespace OMA
namespace TTwist

lemma dot4_eq_sum (x y : Fin 4 → ℤ) : dot4 x y = ∑ i : Fin 4, x i * y i := by
  simp [dot4, Fin.sum_univ_four]

lemma dot4_comm (x y : Fin 4 → ℤ) : dot4 x y = dot4 y x := by unfold dot4; ring

lemma dot4_twist {t : ℕ} (b : ZMod t → Fin 4 → ℤ) (u : ZMod t) (q : Equiv.Perm (Fin 4))
    (hb : ∀ x i, b (u * x) (q i) = b x i) (w w' : ZMod t) :
    dot4 (b (u * w)) (b (u * w')) = dot4 (b w) (b w') := by
  rw [dot4_eq_sum, dot4_eq_sum, ← Equiv.sum_comp q]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hb, hb]

lemma tpaf_mul_unit {t : ℕ} [NeZero t] (b : ZMod t → Fin 4 → ℤ) (u : (ZMod t)ˣ) (q : Equiv.Perm (Fin 4))
    (hb : ∀ x i, b ((u : ZMod t) * x) (q i) = b x i) (s : ZMod t) :
    ∑ w, dot4 (b w) (b (w + (u : ZMod t) * s)) = ∑ w, dot4 (b w) (b (w + s)) := by
  rw [← Equiv.sum_comp (Units.mulLeft u) (fun w => dot4 (b w) (b (w + (u : ZMod t) * s)))]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Units.mulLeft_apply, ← mul_add, dot4_twist b (u : ZMod t) q hb]

lemma tpaf_neg {t : ℕ} [NeZero t] (b : ZMod t → Fin 4 → ℤ) (s : ZMod t) :
    ∑ w, dot4 (b w) (b (w + -s)) = ∑ w, dot4 (b w) (b (w + s)) := by
  rw [← Equiv.sum_comp (Equiv.addRight s) (fun w => dot4 (b w) (b (w + -s)))]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Equiv.coe_addRight, add_neg_cancel_right, dot4_comm]

theorem tPaf_of_twist {t : ℕ} [NeZero t] (b : ZMod t → Fin 4 → ℤ) (u : (ZMod t)ˣ) (q : Equiv.Perm (Fin 4)) (n : ℕ)
    (hb : ∀ x i, b ((u : ZMod t) * x) (q i) = b x i) (reps : List (ZMod t))
    (hreps : ∀ r ∈ reps, ∑ w, dot4 (b w) (b (w + r)) = 0)
    (hcover : ∀ s : ZMod t, s ≠ 0 → ∃ i : Fin n, ∃ r ∈ reps,
      s = (u : ZMod t) ^ (i : ℕ) * r ∨ s = -((u : ZMod t) ^ (i : ℕ) * r)) :
    ∀ s : ZMod t, s ≠ 0 → ∑ w, dot4 (b w) (b (w + s)) = 0 := by
  have hpow : ∀ (i : ℕ) s, ∑ w, dot4 (b w) (b (w + (u : ZMod t) ^ i * s)) = ∑ w, dot4 (b w) (b (w + s)) := by
    intro i
    induction i with
    | zero => intro s; simp
    | succ i ih => intro s; rw [pow_succ', mul_assoc, tpaf_mul_unit b u q hb, ih]
  intro s hs
  obtain ⟨i, r, hr, h | h⟩ := hcover s hs
  · rw [h, hpow, hreps r hr]
  · rw [h, tpaf_neg, hpow, hreps r hr]

/-- The cyclic permutation `1 → 2 → 3 → 1` of the last three coordinates. -/
def cyc : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3

/-- T-matrix quadruple of order 307 (one unit vector `±e_i` per position); row sums (-8, 9, 9, 9); multiplying the
position by 287 (of order 9) permutes the last three sequences cyclically. -/
def tMat307 : ZMod 307 → Fin 4 → ℤ := fun g i =>
  if Nat.testBit ((![195557447407242145980553349776853255414296739955717376724673727082545724338611850023751925761, 1145832858106811172236159907547507882573053020356721796528906128029235385369820633606660240, 7958152633261570270227695235225293525294202034229831024245946386087459449100710091227488, 14295556430658675061607568651605246448297996441101785539183760092665669651609331511200876552] : Fin 4 → ℕ) i) (ZMod.val g) then 1
  else if Nat.testBit ((![48888902285405627346339840465082583985283076851181540023791473437080956038649479359266559488, 526168046030496771206193660749515394556644433821964077917584718956158646107670003790774274, 318537506544291370019833469633083489149010204869167386768297230777720663146377833302982656, 202284192909770127874489693986706906139280157054701537982880919254186763468316463857668] : Fin 4 → ℕ) i) (ZMod.val g) then -1 else 0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem tMat307_unit : ∀ g, ∃ i, tMat307 g = Pi.single i 1 ∨ tMat307 g = Pi.single i (-1) := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem tMat307_twist : ∀ (g : ZMod 307) (i : Fin 4), tMat307 (287 * g) (cyc i) = tMat307 g i := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem tMat307_paf : ∀ s : ZMod 307, s ≠ 0 → ∑ g, dot4 (tMat307 g) (tMat307 (g + s)) = 0 :=
  tPaf_of_twist tMat307 ⟨287, 46, by decide +kernel, by decide +kernel⟩ cyc 9 tMat307_twist
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 21, 24, 25, 26, 39] (by decide +kernel) (by decide +kernel)

/-- T-matrices of order 307 times any symmetric Williamson quadruple on a finite abelian group `H` give a Hadamard
matrix of order `4·307·|H|` (Cooper–Wallis). -/
theorem hadOrder_of_tMat307_mul_W {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (y : H → Fin 4 → ℤ) (hy : ∀ h k, y h k = 1 ∨ y h k = -1) (hsym : ∀ h, y (-h) = y h)
    (hyW : ∀ s : H, s ≠ 0 → ∑ h, dot4 (y h) (y (h + s)) = 0) :
    HadOrder (4 * (307 * Fintype.card H)) := by
  have h := hadOrder_of_T_mul_W (G := ZMod 307) (H := H) tMat307 y tMat307_unit hy hsym tMat307_paf hyW
  rwa [ZMod.card] at h

/-- T-matrix quadruple of order 331 (one unit vector `±e_i` per position); row sums (16, -5, -5, -5); multiplying the
position by 203 (of order 15) permutes the last three sequences cyclically. -/
def tMat331 : ZMod 331 → Fin 4 → ℤ := fun g i =>
  if Nat.testBit ((![33407660563506355294647265048172622684499723009209790018509472766191723697379006376161384726529, 66898298502690463903623440732763426569339177608104173687769125139678101491972492266391612686340, 307715632871677359332892306169124737456888528047413270605102548368572487288091652891267480154046592, 2187517727236574112518953269013298964653562481642129886591914777923222889503327521009837840462266624] : Fin 4 → ℕ) i) (ZMod.val g) then 1
  else if Nat.testBit ((![1110721603404707712632574283552499896730015004457755585343164376698280219796361979062422828673466386, 4812236912677254938027642876353974592041574589361023850429107713701575888276684939620826927599680, 137771424622031361053794171033813456604345127828435803533527250906773131959624732130512918289590792, 625862518559289851449564510884370764620232306320711988963696872611449824137879924914721906541724704] : Fin 4 → ℕ) i) (ZMod.val g) then -1 else 0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem tMat331_unit : ∀ g, ∃ i, tMat331 g = Pi.single i 1 ∨ tMat331 g = Pi.single i (-1) := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem tMat331_twist : ∀ (g : ZMod 331) (i : Fin 4), tMat331 (203 * g) (cyc i) = tMat331 g i := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem tMat331_paf : ∀ s : ZMod 331, s ≠ 0 → ∑ g, dot4 (tMat331 g) (tMat331 (g + s)) = 0 :=
  tPaf_of_twist tMat331 ⟨203, 256, by decide +kernel, by decide +kernel⟩ cyc 15 tMat331_twist
    [1, 3, 5, 7, 9, 15, 17, 19, 23, 25, 29] (by decide +kernel) (by decide +kernel)

/-- T-matrices of order 331 times any symmetric Williamson quadruple on a finite abelian group `H` give a Hadamard
matrix of order `4·331·|H|` (Cooper–Wallis). -/
theorem hadOrder_of_tMat331_mul_W {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (y : H → Fin 4 → ℤ) (hy : ∀ h k, y h k = 1 ∨ y h k = -1) (hsym : ∀ h, y (-h) = y h)
    (hyW : ∀ s : H, s ≠ 0 → ∑ h, dot4 (y h) (y (h + s)) = 0) :
    HadOrder (4 * (331 * Fintype.card H)) := by
  have h := hadOrder_of_T_mul_W (G := ZMod 331) (H := H) tMat331 y tMat331_unit hy hsym tMat331_paf hyW
  rwa [ZMod.card] at h

end TTwist
end OMA
