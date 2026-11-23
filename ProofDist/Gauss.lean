/-
Theorem 3: Gauss's sum,  (0 + 1 + ⋯ + n) · 2 = n (n + 1).

Proofs
  I       induction with `ring`                               (base)
  I'      induction as an explicit recursor + a step lemma     (same)
  Iplus   induction with every rewriting step spelled out      (same, finer)
  Ialpha  I with every bound name changed                      (alpha-variant)
  Gp      Gauss pairing: add the sum to its reflection          (similar)
  H       hockey-stick identity  ∑ C(i,1) = C(n+1,2)            (dissimilar)
  B       Faulhaber's formula with Bernoulli numbers            (dissimilar)
-/
import Mathlib

namespace PD.Gauss

open Finset

/-- Gauss's summation formula. -/
abbrev Claim : Prop := ∀ n : ℕ, (∑ i ∈ range (n + 1), i) * 2 = n * (n + 1)

-- @proof gauss/I
theorem I : Claim := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_mul, ih]
    ring
-- @end

-- @proof gauss/I'
theorem Aux.step (n : ℕ) :
    (∑ i ∈ range (n + 1 + 1), i) * 2 = (∑ i ∈ range (n + 1), i) * 2 + 2 * (n + 1) := by
  rw [sum_range_succ]
  ring

theorem I' : Claim := fun n =>
  Nat.rec (motive := fun n => (∑ i ∈ range (n + 1), i) * 2 = n * (n + 1))
    (by simp)
    (fun n ih => by
      show (∑ i ∈ range (n + 1 + 1), i) * 2 = (n + 1) * (n + 1 + 1)
      rw [Aux.step, ih]; ring)
    n
-- @end

-- @proof gauss/Iplus
theorem Iplus : Claim := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.add_mul, ih]
    -- n (n+1) + (n+1)·2 = (n+1)(n+2)
    show n * (n + 1) + (n + 1) * 2 = (n + 1) * (n + 2)
    rw [Nat.mul_comm n (n + 1), ← Nat.mul_add]
-- @end

-- @proof gauss/Ialpha
theorem Ialpha : Claim := by
  intro m
  induction m with
  | zero => simp
  | succ m IH =>
    rw [sum_range_succ, add_mul, IH]
    ring
-- @end

-- @proof gauss/Gp
theorem Gp : Claim := by
  intro n
  have hrefl : ∑ i ∈ range (n + 1), (n - i) = ∑ i ∈ range (n + 1), i := by
    simpa using sum_range_reflect (fun i => i) (n + 1)
  calc (∑ i ∈ range (n + 1), i) * 2
      = ∑ i ∈ range (n + 1), i + ∑ i ∈ range (n + 1), (n - i) := by
        rw [hrefl, mul_two]
    _ = ∑ i ∈ range (n + 1), (i + (n - i)) := sum_add_distrib.symm
    _ = ∑ _i ∈ range (n + 1), n :=
        sum_congr rfl fun i hi => add_tsub_cancel_of_le (by have := mem_range.mp hi; omega)
    _ = n * (n + 1) := by rw [sum_const, card_range, smul_eq_mul, Nat.mul_comm]
-- @end

-- @proof gauss/H
theorem H : Claim := by
  intro n
  -- hockey stick:  ∑_{i ≤ n} i = ∑_{i ≤ n} C(i,1) = C(n+1, 2)
  have hsum : ∑ i ∈ range (n + 1), i = (n + 1).choose 2 := by
    cases n with
    | zero => simp
    | succ m =>
      rw [sum_range_succ', add_zero]
      simpa [Nat.choose_one_right] using Nat.sum_range_add_choose m 1
  -- (n+1)·C(n,1) = C(n+1,2)·2
  have hchoose : (n + 1).choose 2 * 2 = (n + 1) * n := by
    simpa [Nat.choose_one_right] using (Nat.add_one_mul_choose_eq n 1).symm
  rw [hsum, hchoose, Nat.mul_comm]
-- @end

-- @proof gauss/B
theorem B : Claim := by
  intro n
  -- Faulhaber with p = 1:  ∑_{k<n+1} k = Σ_{i≤1} B_i C(2,i) (n+1)^{2-i} / 2
  have h := sum_range_pow (n + 1) 1
  simp only [pow_one] at h
  have hq : (∑ i ∈ range (n + 1), (i : ℚ)) * 2 = (n : ℚ) * (n + 1) := by
    rw [h]
    norm_num [sum_range_succ, bernoulli_zero, bernoulli_one] <;> ring
  apply Nat.cast_injective (R := ℚ)
  push_cast
  linarith [hq]
-- @end

end PD.Gauss
