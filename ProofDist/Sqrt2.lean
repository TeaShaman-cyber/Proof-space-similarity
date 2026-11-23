/-
Theorem 2: √2 is irrational, stated over ℕ as
  "a² = 2b² forces b = 0".

Proofs
  P       parity + strong induction (infinite descent)        (base)
  P'      the same, as two lemmas (2 ∣ n² → 2 ∣ n; descent step) (same)
  Pplus   P with every arithmetic step spelled out              (same, finer)
  Palpha  P with every bound name changed                       (alpha-variant)
  T       Tennenbaum's descent (a,b) ↦ (2b−a, a−b)              (similar)
  V       2-adic valuation parity (factorisation)               (similar)
  R       via Mathlib's `irrational_sqrt_two` over ℝ            (dissimilar)
-/
import Mathlib

namespace PD.Sqrt2

/-- `a² = 2 b²` has no solution with `b ≠ 0`. -/
abbrev Claim : Prop := ∀ a b : ℕ, a ^ 2 = 2 * b ^ 2 → b = 0

-- @proof sqrt2/P
theorem P : Claim := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b h
    -- a is even
    obtain ⟨c, rfl⟩ : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow (⟨b ^ 2, h⟩ : 2 ∣ a ^ 2)
    have hb : b ^ 2 = 2 * c ^ 2 := by nlinarith [h]
    -- hence b is even
    obtain ⟨d, rfl⟩ : 2 ∣ b := Nat.prime_two.dvd_of_dvd_pow (⟨c ^ 2, hb⟩ : 2 ∣ b ^ 2)
    have hc : c ^ 2 = 2 * d ^ 2 := by nlinarith [hb]
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0
      have hd : d = 0 := by simpa using hc
      simp [hd]
    · have hd : d = 0 := ih c (by omega) d hc
      simp [hd]
-- @end

-- @proof sqrt2/P'
theorem Aux.two_dvd_of_two_dvd_sq {n : ℕ} (h : 2 ∣ n ^ 2) : 2 ∣ n :=
  Nat.prime_two.dvd_of_dvd_pow h

theorem Aux.descent {a b : ℕ} (h : a ^ 2 = 2 * b ^ 2) :
    ∃ c d, a = 2 * c ∧ b = 2 * d ∧ c ^ 2 = 2 * d ^ 2 := by
  obtain ⟨c, rfl⟩ := Aux.two_dvd_of_two_dvd_sq ⟨b ^ 2, h⟩
  have hb : b ^ 2 = 2 * c ^ 2 := by nlinarith [h]
  obtain ⟨d, rfl⟩ := Aux.two_dvd_of_two_dvd_sq ⟨c ^ 2, hb⟩
  exact ⟨c, d, rfl, rfl, by nlinarith [hb]⟩

theorem P' : Claim := fun a => Nat.strong_induction_on a fun a ih b h => by
  obtain ⟨c, d, rfl, rfl, hcd⟩ := Aux.descent h
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc
    have hd : d = 0 := by simpa using hcd
    simp [hd]
  · simp [ih c (by omega) d hcd]
-- @end

-- @proof sqrt2/Pplus
/-- Parity argument for `2 ∣ n² → 2 ∣ n`, without appeal to primality. -/
theorem Aux.two_dvd_of_two_dvd_sq' {n : ℕ} (h : 2 ∣ n ^ 2) : 2 ∣ n := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k, by omega⟩
  · exfalso
    subst hk
    have e : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
    rw [e] at h
    generalize 2 * k ^ 2 + 2 * k = m at h
    omega

theorem Pplus : Claim := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b h
    obtain ⟨c, rfl⟩ : 2 ∣ a := Aux.two_dvd_of_two_dvd_sq' ⟨b ^ 2, h⟩
    have e1 : (2 * c) ^ 2 = 2 * (2 * c ^ 2) := by ring
    have hb : b ^ 2 = 2 * c ^ 2 := (mul_left_cancel₀ two_ne_zero (e1.symm.trans h)).symm
    obtain ⟨d, rfl⟩ : 2 ∣ b := Aux.two_dvd_of_two_dvd_sq' ⟨c ^ 2, hb⟩
    have e2 : (2 * d) ^ 2 = 2 * (2 * d ^ 2) := by ring
    have hc : c ^ 2 = 2 * d ^ 2 := (mul_left_cancel₀ two_ne_zero (e2.symm.trans hb)).symm
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0
      have h2d2 : 2 * d ^ 2 = 0 := by rw [← hc]; norm_num
      have hd2 : d ^ 2 = 0 := (mul_eq_zero.mp h2d2).resolve_left two_ne_zero
      have hd : d = 0 := (pow_eq_zero_iff two_ne_zero).mp hd2
      rw [hd]
    · have hlt : c < 2 * c := by omega
      have hd : d = 0 := ih c hlt d hc
      rw [hd]
-- @end

-- @proof sqrt2/Palpha
theorem Palpha : Claim := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x IH =>
    intro y hxy
    obtain ⟨u, rfl⟩ : 2 ∣ x := Nat.prime_two.dvd_of_dvd_pow (⟨y ^ 2, hxy⟩ : 2 ∣ x ^ 2)
    have hy : y ^ 2 = 2 * u ^ 2 := by nlinarith [hxy]
    obtain ⟨w, rfl⟩ : 2 ∣ y := Nat.prime_two.dvd_of_dvd_pow (⟨u ^ 2, hy⟩ : 2 ∣ y ^ 2)
    have hu : u ^ 2 = 2 * w ^ 2 := by nlinarith [hy]
    rcases Nat.eq_zero_or_pos u with hu0 | hu0
    · subst hu0
      have hw : w = 0 := by simpa using hu
      simp [hw]
    · have hw : w = 0 := IH u (by omega) w hu
      simp [hw]
-- @end

-- @proof sqrt2/T
theorem T : Claim := by
  intro a b
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    intro h
    by_contra hb0
    have hb : 0 < b := Nat.pos_of_ne_zero hb0
    have hb2 : 0 < b ^ 2 := pow_pos hb 2
    -- b < a < 2b
    have hba : b < a := by
      by_contra hc
      push Not at hc
      have : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hc 2
      omega
    have hab : a < 2 * b := by
      by_contra hc
      push Not at hc
      have h4 : (2 * b) ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hc 2
      have e : (2 * b) ^ 2 = 4 * b ^ 2 := by ring
      omega
    -- write a = b + x and b = x + y; then y² = 2x² with x < b
    obtain ⟨x, rfl⟩ : ∃ x, a = b + x := ⟨a - b, by omega⟩
    obtain ⟨y, rfl⟩ : ∃ y, b = x + y := ⟨b - x, by omega⟩
    have hxy : y ^ 2 = 2 * x ^ 2 := by nlinarith [h]
    have hx : x = 0 := ih x (by omega) y hxy
    subst hx
    have hy : y = 0 := by simpa using hxy
    omega
-- @end

-- @proof sqrt2/V
theorem V : Claim := by
  intro a b h
  by_contra hb
  have key := congrArg (fun n => n.factorization 2) h
  simp only [Nat.factorization_pow, Nat.factorization_mul two_ne_zero (pow_ne_zero 2 hb),
    Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul, Nat.prime_two.factorization_self] at key
  omega
-- @end

-- @proof sqrt2/R
theorem R : Claim := by
  intro a b h
  by_contra hb
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hsq : ((a : ℝ) / b) ^ 2 = 2 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hbR)]
    exact_mod_cast h
  have hsqrt : Real.sqrt 2 = (a : ℝ) / b := by
    rw [← hsq, Real.sqrt_sq (by positivity)]
  exact (irrational_iff_ne_rational _).mp irrational_sqrt_two a b (by exact_mod_cast hb)
    (by simp [hsqrt])
-- @end

end PD.Sqrt2
