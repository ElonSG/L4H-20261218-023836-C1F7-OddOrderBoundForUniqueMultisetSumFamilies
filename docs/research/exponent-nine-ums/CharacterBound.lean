import Target
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

open scoped BigOperators

namespace GenkinOddCharacter

private def signs : Fin 3 → ℤ := ![0, 1, -1]

private theorem signs_bound (j : Fin 3) : -1 ≤ signs j ∧ signs j ≤ 1 := by
  fin_cases j <;> decide

private theorem signs_eq_zero (j : Fin 3) : signs j = 0 ↔ j = 0 := by
  fin_cases j <;> decide

private theorem character_sum {ι G : Type*} [Fintype ι] [AddCommGroup G]
    (x : ι → G) (ψ : AddChar G ℂ) (w : ι → ℝ) (z : ι → Fin 3) :
    (∏ i, ((if z i = 0 then 1 else (w i : ℂ) / 2) * ψ (signs (z i) • x i))) =
      (∏ i, if z i = 0 then 1 else (w i : ℂ) / 2) * ψ (∑ i, signs (z i) • x i) := by
  rw [Finset.prod_mul_distrib]
  congr 1
  exact (map_prod ψ.toMonoidHom _ _).symm

private theorem signed_orthogonal {ι G : Type*} [Fintype ι] [Fintype G] [AddCommGroup G]
    (x : ι → G) (w : ι → ℝ)
    (independent : ∀ a : ι → ℤ, (∀ i, -1 ≤ a i ∧ a i ≤ 1) →
      (∑ i, a i • x i) = 0 → a = 0) :
    (∑ ψ : AddChar G ℂ, ∏ i,
      (1 + (w i : ℂ) / 2 * (ψ (x i) + ψ (-x i)))) = (Fintype.card G : ℂ) := by
  classical
  have expand (ψ : AddChar G ℂ) (i : ι) :
      1 + (w i : ℂ) / 2 * (ψ (x i) + ψ (-x i)) =
        ∑ z : Fin 3, (if z = 0 then 1 else (w i : ℂ) / 2) * ψ (signs z • x i) := by
    simp [Fin.sum_univ_succ, signs, mul_add]
  simp_rw [expand, Fintype.prod_sum, character_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have vanish (z : ι → Fin 3) : ((∑ i, signs (z i) • x i) = 0) ↔ z = 0 := by
    constructor
    · intro hz
      have h := independent (fun i => signs (z i)) (fun i => signs_bound (z i)) hz
      funext i
      exact (signs_eq_zero _).mp (congrFun h i)
    · intro hz
      subst z
      simp [signs]
  simp_rw [AddChar.sum_apply_eq_ite, vanish]
  rw [Finset.sum_eq_single (0 : ι → Fin 3)]
  · simp
  · intro z _ hz
    simp [hz]
  · simp

private theorem real_factor {G : Type*} [AddCommGroup G] [Finite G]
    (ψ : AddChar G ℂ) (x : G) (w : ℝ) :
    1 + (w : ℂ) / 2 * (ψ x + ψ (-x)) = ((1 + w * (ψ x).re : ℝ) : ℂ) := by
  have inverse : ψ (-x) = star (ψ x) := by
    rw [ψ.map_neg_eq_inv]
    exact AddChar.inv_apply_eq_conj ψ x
  rw [inverse]
  apply Complex.ext
  · simp [Complex.div_ofNat_re]
    ring
  · simp [Complex.div_ofNat_im]

/-- The signed-subset character bound with independently chosen real weights. -/
theorem weighted_bound {ι G : Type*} [Fintype ι] [Fintype G] [AddCommGroup G]
    (x : ι → G) (w : ι → ℝ)
    (independent : ∀ a : ι → ℤ, (∀ i, -1 ≤ a i ∧ a i ≤ 1) →
      (∑ i, a i • x i) = 0 → a = 0)
    (nonnegative : ∀ (ψ : AddChar G ℂ) i, 0 ≤ 1 + w i * (ψ (x i)).re) :
    ∏ i, (1 + w i) ≤ (Fintype.card G : ℝ) := by
  classical
  have eq := signed_orthogonal x w independent
  simp_rw [real_factor, ← Complex.ofReal_prod, ← Complex.ofReal_sum] at eq
  have sumEq : (∑ ψ : AddChar G ℂ, ∏ i, (1 + w i * (ψ (x i)).re)) = Fintype.card G := by
    exact_mod_cast eq
  rw [← sumEq]
  have trivial : (∏ i, (1 + w i * ((1 : AddChar G ℂ) (x i)).re)) = ∏ i, (1 + w i) := by
    simp
  rw [← trivial]
  exact Finset.single_le_sum (fun ψ _ => Finset.prod_nonneg (fun i _ => nonnegative ψ i))
    (Finset.mem_univ (1 : AddChar G ℂ))

private theorem anchored_independent {m : ℕ} {G : Type*} [AddCommGroup G]
    (g : Fin (m + 1) → G)
    (unique : ∀ k : Fin (m + 1) → ℕ, (∑ i, k i) = m + 1 →
      (∑ i, k i • g i) = ∑ i, g i → k = fun _ => 1)
    (a : Fin m → ℤ) (bounded : ∀ i, -1 ≤ a i ∧ a i ≤ 1)
    (zero : ∑ i, a i • (g i.succ - g 0) = 0) : a = 0 := by
  have oneSide (b : Fin m → ℤ) (bLow : ∀ i, -1 ≤ b i) (bSum : ∑ i, b i ≤ 0)
      (bValue : ∑ i, b i • (g i.succ - g 0) = 0) : b = 0 := by
    let z : Fin (m + 1) → ℤ := Fin.cons (-(∑ i, b i)) b
    have low (i : Fin (m + 1)) : -1 ≤ z i := by
      refine Fin.cases ?_ (fun j => ?_) i
      · change -1 ≤ -(∑ i, b i)
        omega
      · exact bLow j
    have balanced : ∑ i, z i = 0 := by simp [z, Fin.sum_univ_succ]
    have weighted : ∑ i, z i • g i = 0 := by
      rw [Fin.sum_univ_succ]
      change (-(∑ i, b i)) • g 0 + ∑ i, b i • g i.succ = 0
      simp only [zsmul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at bValue
      rw [neg_zsmul, add_comm, ← sub_eq_add_neg]
      exact bValue
    let k (i : Fin (m + 1)) := (z i + 1).toNat
    have cast (i : Fin (m + 1)) : (k i : ℤ) = z i + 1 := Int.toNat_of_nonneg (by linarith [low i])
    have mass : ∑ i, k i = m + 1 := by
      exact_mod_cast (show ((∑ i, k i : ℕ) : ℤ) = (m + 1 : ℕ) by
        simp [cast, Finset.sum_add_distrib, balanced])
    have value : ∑ i, k i • g i = ∑ i, g i := by
      simp only [← natCast_zsmul, cast, add_zsmul, one_zsmul, Finset.sum_add_distrib]
      rw [weighted, zero_add]
    funext i
    have h := cast i.succ
    rw [unique k mass value] at h
    change (1 : ℤ) = b i + 1 at h
    exact add_left_inj (a := (1 : ℤ)).mp h.symm
  by_cases hsum : ∑ i, a i ≤ 0
  · exact oneSide a (fun i => (bounded i).1) hsum zero
  · have neg := oneSide (-a) (fun i => by
      change -1 ≤ -(a i)
      linarith [(bounded i).2])
      (by simp only [Pi.neg_apply, Finset.sum_neg_distrib]; omega)
      (by simp [Pi.neg_apply, Finset.sum_neg_distrib, zero])
    exact neg_eq_zero.mp neg

private theorem ninth_root_re {z : ℂ} (root : z ^ 9 = 1) (unit : ‖z‖ = 1) :
    -16 / 17 ≤ z.re := by
  have norm : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.sq_norm z
    rw [unit, Complex.normSq_apply] at h
    nlinarith
  have lower : -1 ≤ z.re := by
    have b := Complex.abs_re_le_norm z
    rw [unit] at b
    linarith [neg_le_abs z.re]
  have third : z ^ 3 = 1 ∨ (z ^ 3) ^ 2 + z ^ 3 + 1 = 0 := by
    have fac : (z ^ 3 - 1) * ((z ^ 3) ^ 2 + z ^ 3 + 1) = 0 := by
      calc
        _ = z ^ 9 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr root
    rcases mul_eq_zero.mp fac with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr h
  by_contra! small
  have cubic : (z ^ 3).re = 4 * z.re ^ 3 - 3 * z.re := by
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]
    linear_combination -3 * z.re * norm
  have cubicLt : (z ^ 3).re < -1 / 2 := by
    have d : 0 < -(z.re + 16 / 17) := by linarith
    have e : 0 < 4 * (z.re ^ 2 + z.re * (-16 / 17) + (-16 / 17) ^ 2) - 3 := by
      have re2 := mul_pos (by linarith : 0 < -z.re) (by linarith : 0 < -z.re - 16 / 17)
      nlinarith
    rw [cubic]
    nlinarith [mul_pos d e]
  rcases third with third | third
  · rw [third] at cubicLt
    norm_num at cubicLt
  · have thirdNorm : (z ^ 3).re ^ 2 + (z ^ 3).im ^ 2 = 1 := by
      have h := Complex.sq_norm (z ^ 3)
      rw [norm_pow, unit, Complex.normSq_apply] at h
      nlinarith
    have h := congrArg Complex.re third
    simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re] at h
    have factor : (2 * (z ^ 3).re + 1) * (z ^ 3).re = 0 := by nlinarith
    rcases mul_eq_zero.mp factor with h | h <;> linarith

/-- If nine kills every anchored difference, the ambient order is at least
`(33/16)^m` for an `m+1` label family. -/
theorem nine_character_bound {m : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    (g : Fin (m + 1) → G)
    (unique : ∀ k : Fin (m + 1) → ℕ, (∑ i, k i) = m + 1 →
      (∑ i, k i • g i) = ∑ i, g i → k = fun _ => 1)
    (nine : ∀ i : Fin m, 9 • (g i.succ - g 0) = 0) :
    (33 / 16 : ℝ) ^ m ≤ Fintype.card G := by
  have h := weighted_bound (fun i : Fin m => g i.succ - g 0) (fun _ => 17 / 16)
    (anchored_independent g unique) (fun ψ i => by
      have hroot : (ψ (g i.succ - g 0)) ^ 9 = 1 := by
        rw [← ψ.map_nsmul_eq_pow, nine i, ψ.map_zero_eq_one]
      have re := ninth_root_re hroot (ψ.norm_apply _)
      linarith)
  norm_num [Finset.prod_const] at h
  simpa only [div_pow] using h

/-- With one nonanchor difference killed by three, the same estimate gains
one factor of three in place of a factor of `33/16`. -/
theorem nine_character_bound_with_three {m : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    (g : Fin (m + 1) → G)
    (unique : ∀ k : Fin (m + 1) → ℕ, (∑ i, k i) = m + 1 →
      (∑ i, k i • g i) = ∑ i, g i → k = fun _ => 1)
    (nine : ∀ i : Fin m, 9 • (g i.succ - g 0) = 0)
    (j : Fin m) (three : 3 • (g j.succ - g 0) = 0) :
    3 * (33 / 16 : ℝ) ^ (m - 1) ≤ Fintype.card G := by
  have nonneg (ψ : AddChar G ℂ) (i : Fin m) :
      0 ≤ 1 + (if i = j then 2 else (17 / 16 : ℝ)) * (ψ (g i.succ - g 0)).re := by
    by_cases hi : i = j
    · subst i
      rw [ite_eq_left rfl]
      let z := ψ (g j.succ - g 0)
      have root : z ^ 3 = 1 := by
        dsimp [z]
        rw [← ψ.map_nsmul_eq_pow, three, ψ.map_zero_eq_one]
      by_cases h : z = 1
      · simp [z] at h
        rw [h]
        norm_num
      · have factored : (z - 1) * (z ^ 2 + z + 1) = 0 := by
          calc
            _ = z ^ 3 - 1 := by ring
            _ = 0 := sub_eq_zero.mpr root
        have quad := (mul_eq_zero.mp factored).resolve_left (sub_ne_zero.mpr h)
        have unit : ‖z‖ = 1 := ψ.norm_apply _
        have norm := Complex.sq_norm z
        rw [unit, Complex.normSq_apply] at norm
        have re := congrArg Complex.re quad
        simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re] at re
        have factor : (2 * z.re + 1) * z.re = 0 := by nlinarith
        change 0 ≤ 1 + 2 * z.re
        rcases mul_eq_zero.mp factor with h | h <;> linarith
    · rw [ite_eq_right hi]
      have root : (ψ (g i.succ - g 0)) ^ 9 = 1 := by
        rw [← ψ.map_nsmul_eq_pow, nine i, ψ.map_zero_eq_one]
      have re := ninth_root_re root (ψ.norm_apply _)
      linarith
  have bound := weighted_bound (fun i : Fin m => g i.succ - g 0)
    (fun i => if i = j then 2 else 17 / 16) (anchored_independent g unique) nonneg
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)] at bound
  have rest : (∏ i ∈ (Finset.univ.erase j), (1 + (if i = j then 2 else (17 / 16 : ℝ)))) =
      (33 / 16 : ℝ) ^ (m - 1) := by
    rw [Finset.prod_congr rfl (g := fun _ => (33 / 16 : ℝ)) (fun i hi => by
      rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
      norm_num), Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin]
  rw [rest] at bound
  convert bound using 1
  norm_num

#print axioms weighted_bound
#print axioms nine_character_bound
#print axioms nine_character_bound_with_three

end GenkinOddCharacter
