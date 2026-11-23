/-
Theorem 1: there are infinitely many primes, stated as
  "no finite set is exactly the set of primes".

Proofs
  E       Euclid, by contradiction                         (base)
  E'      Euclid as a general lemma + corollary            (same)
  Eplus   Euclid with the divisibility step spelled out    (same, finer)
  Ealpha  E with every bound name changed                  (alpha-variant; property P4 only)
  M       via Mathlib's `Nat.exists_infinite_primes` (n!+1) (similar)
  G       Goldbach: Fermat numbers + pigeonhole            (similar)
  F       Furstenberg: arithmetic-progression topology     (dissimilar)
  Eu      Euler/Erdős: ∑ 1/p diverges                      (dissimilar)

Each proof is delimited by `-- @proof <id>` / `-- @end` markers, which the
analysis scripts use to extract the source text.
-/
import Mathlib

namespace PD.Primes

/-- No finite set is exactly the set of primes. -/
abbrev Claim : Prop := ¬ ∃ S : Finset ℕ, ∀ p, Nat.Prime p ↔ p ∈ S

-- @proof primes/E
theorem E : Claim := by
  rintro ⟨S, hS⟩
  have hpos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => ((hS p).2 hp).pos
  have hN : (∏ p ∈ S, p) + 1 ≠ 1 := by omega
  have hq : (Nat.minFac ((∏ p ∈ S, p) + 1)).Prime := Nat.minFac_prime hN
  have hqS : Nat.minFac ((∏ p ∈ S, p) + 1) ∈ S := (hS _).1 hq
  have hdvd_prod : Nat.minFac ((∏ p ∈ S, p) + 1) ∣ ∏ p ∈ S, p :=
    Finset.dvd_prod_of_mem (fun p => p) hqS
  have hdvd_N : Nat.minFac ((∏ p ∈ S, p) + 1) ∣ (∏ p ∈ S, p) + 1 := Nat.minFac_dvd _
  have hdvd_one : Nat.minFac ((∏ p ∈ S, p) + 1) ∣ 1 := (Nat.dvd_add_right hdvd_prod).mp hdvd_N
  exact hq.one_lt.ne' (Nat.dvd_one.mp hdvd_one)
-- @end

-- @proof primes/E'
/-- Every finite set of primes misses some prime. -/
theorem Aux.missingPrime (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Prime p) :
    ∃ q, Nat.Prime q ∧ q ∉ T := by
  have hpos : 0 < ∏ p ∈ T, p := Finset.prod_pos fun p hp => (hT p hp).pos
  have hq : (Nat.minFac ((∏ p ∈ T, p) + 1)).Prime := Nat.minFac_prime (by omega)
  refine ⟨Nat.minFac ((∏ p ∈ T, p) + 1), hq, fun hmem => ?_⟩
  have h1 : Nat.minFac ((∏ p ∈ T, p) + 1) ∣ 1 :=
    (Nat.dvd_add_right (Finset.dvd_prod_of_mem (fun p => p) hmem)).mp (Nat.minFac_dvd _)
  exact hq.one_lt.ne' (Nat.dvd_one.mp h1)

theorem E' : Claim := by
  rintro ⟨U, hU⟩
  obtain ⟨q, hq, hqU⟩ := Aux.missingPrime U fun p hp => (hU p).2 hp
  exact hqU ((hU q).1 hq)
-- @end

-- @proof primes/Eplus
theorem Eplus : Claim := by
  rintro ⟨S, hS⟩
  have hpos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => ((hS p).2 hp).pos
  have hN : (∏ p ∈ S, p) + 1 ≠ 1 := by omega
  have hq : (Nat.minFac ((∏ p ∈ S, p) + 1)).Prime := Nat.minFac_prime hN
  have hqS : Nat.minFac ((∏ p ∈ S, p) + 1) ∈ S := (hS _).1 hq
  -- split the product at q:  ∏ S = q * ∏ (S \ {q})
  have hsplit : Nat.minFac ((∏ p ∈ S, p) + 1) * ∏ p ∈ S.erase (Nat.minFac ((∏ p ∈ S, p) + 1)), p
      = ∏ p ∈ S, p := Finset.mul_prod_erase S (fun p => p) hqS
  have hdvd_prod : Nat.minFac ((∏ p ∈ S, p) + 1) ∣ ∏ p ∈ S, p := by
    have h := Nat.dvd_mul_right (Nat.minFac ((∏ p ∈ S, p) + 1))
      (∏ p ∈ S.erase (Nat.minFac ((∏ p ∈ S, p) + 1)), p)
    rwa [hsplit] at h
  have hdvd_N : Nat.minFac ((∏ p ∈ S, p) + 1) ∣ (∏ p ∈ S, p) + 1 := Nat.minFac_dvd _
  have hdvd_one : Nat.minFac ((∏ p ∈ S, p) + 1) ∣ 1 := (Nat.dvd_add_right hdvd_prod).mp hdvd_N
  -- a divisor of 1 is at most 1, but a prime is at least 2
  have hle : Nat.minFac ((∏ p ∈ S, p) + 1) ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd_one
  have hge : 2 ≤ Nat.minFac ((∏ p ∈ S, p) + 1) := hq.two_le
  omega
-- @end

-- @proof primes/Ealpha
theorem Ealpha : Claim := by
  rintro ⟨T, hT⟩
  have hpos' : 0 < ∏ r ∈ T, r := Finset.prod_pos fun r hr => ((hT r).2 hr).pos
  have hM : (∏ r ∈ T, r) + 1 ≠ 1 := by omega
  have hr : (Nat.minFac ((∏ r ∈ T, r) + 1)).Prime := Nat.minFac_prime hM
  have hrT : Nat.minFac ((∏ r ∈ T, r) + 1) ∈ T := (hT _).1 hr
  have h1 : Nat.minFac ((∏ r ∈ T, r) + 1) ∣ ∏ r ∈ T, r :=
    Finset.dvd_prod_of_mem (fun r => r) hrT
  have h2 : Nat.minFac ((∏ r ∈ T, r) + 1) ∣ (∏ r ∈ T, r) + 1 := Nat.minFac_dvd _
  have h3 : Nat.minFac ((∏ r ∈ T, r) + 1) ∣ 1 := (Nat.dvd_add_right h1).mp h2
  exact hr.one_lt.ne' (Nat.dvd_one.mp h3)
-- @end

-- @proof primes/M
theorem M : Claim := by
  rintro ⟨S, hS⟩
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (S.sup id + 1)
  have hle : p ≤ S.sup id := Finset.le_sup (f := id) ((hS p).1 hpp)
  omega
-- @end

-- @proof primes/G
theorem G : Claim := by
  rintro ⟨S, hS⟩
  have hprime : ∀ i, (Nat.minFac (Nat.fermatNumber i)).Prime := fun i =>
    Nat.minFac_prime (by have := Nat.three_le_fermatNumber i; omega)
  -- i ↦ minFac (F i) maps {0, …, |S|} into S
  have hmaps : Set.MapsTo (fun i => Nat.minFac (Nat.fermatNumber i))
      (Finset.range (S.card + 1) : Set ℕ) (S : Set ℕ) :=
    fun i _ => (hS _).1 (hprime i)
  -- pigeonhole: two distinct Fermat numbers share their least prime factor
  obtain ⟨i, -, j, -, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp) hmaps
  have h1 : Nat.minFac (Nat.fermatNumber i) ∣ Nat.fermatNumber i := Nat.minFac_dvd _
  have h2 : Nat.minFac (Nat.fermatNumber i) ∣ Nat.fermatNumber j := by
    rw [show Nat.minFac (Nat.fermatNumber i) = Nat.minFac (Nat.fermatNumber j) from heq]
    exact Nat.minFac_dvd _
  -- Goldbach: distinct Fermat numbers are coprime
  have h3 := Nat.eq_one_of_dvd_coprimes (Nat.coprime_fermatNumber_fermatNumber hij) h1 h2
  exact (hprime i).one_lt.ne' h3
-- @end

-- @proof primes/F
namespace Furst

/-- Furstenberg's topology on ℤ: `U` is open iff around each of its points it
contains a full arithmetic progression. -/
def IsAPOpen (U : Set ℤ) : Prop := ∀ x ∈ U, ∃ m : ℤ, 0 < m ∧ ∀ k : ℤ, x + m * k ∈ U

@[instance_reducible]
def topology : TopologicalSpace ℤ where
  IsOpen := IsAPOpen
  isOpen_univ := fun x _ => ⟨1, one_pos, fun _ => Set.mem_univ _⟩
  isOpen_inter := by
    intro U V hU hV x hx
    obtain ⟨hxU, hxV⟩ := Set.mem_inter_iff x U V |>.mp hx
    obtain ⟨m, hm, hmU⟩ := hU x hxU
    obtain ⟨n, hn, hnV⟩ := hV x hxV
    refine ⟨m * n, mul_pos hm hn, fun k => Set.mem_inter ?_ ?_⟩
    · have e : x + m * n * k = x + m * (n * k) := by ring
      rw [e]; exact hmU (n * k)
    · have e : x + m * n * k = x + n * (m * k) := by ring
      rw [e]; exact hnV (m * k)
  isOpen_sUnion := by
    intro s hs x hx
    obtain ⟨U, hUs, hxU⟩ := Set.mem_sUnion.mp hx
    obtain ⟨m, hm, hmU⟩ := hs U hUs x hxU
    exact ⟨m, hm, fun k => Set.mem_sUnion.mpr ⟨U, hUs, hmU k⟩⟩

attribute [local instance] topology

/-- Nonempty open sets are infinite. -/
theorem infinite_of_open {U : Set ℤ} (hU : IsOpen U) (hne : U.Nonempty) : U.Infinite := by
  have hU' : IsAPOpen U := hU
  obtain ⟨x, hx⟩ := hne
  obtain ⟨m, hm, hmU⟩ := hU' x hx
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℤ => x + m * k) ?_ hmU
  intro a b hab
  have hab' : m * a = m * b := by simpa using hab
  exact mul_left_cancel₀ hm.ne' hab'

/-- The multiples of `p > 0` form a closed set. -/
theorem isClosed_multiples (p : ℤ) (hp : 0 < p) : IsClosed {x : ℤ | p ∣ x} := by
  rw [← isOpen_compl_iff]
  show IsAPOpen {x : ℤ | p ∣ x}ᶜ
  intro x hx
  refine ⟨p, hp, fun k => ?_⟩
  intro hk
  apply hx
  have h : p ∣ x + p * k - p * k := dvd_sub hk (dvd_mul_right p k)
  simpa using h

/-- If `S` is exactly the set of primes, the union of the `pℤ` is `ℤ \ {±1}`. -/
theorem union_multiples (S : Finset ℕ) (hS : ∀ p, Nat.Prime p ↔ p ∈ S) :
    (⋃ p ∈ S, {x : ℤ | (p : ℤ) ∣ x}) = {x : ℤ | x ≠ 1 ∧ x ≠ -1} := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨p, hpS, hpx⟩
    have hp := (hS p).2 hpS
    have hne : ¬ (p : ℤ) ∣ 1 := by
      intro h
      have h1 : p ∣ 1 := by simpa using Int.ofNat_dvd_left.mp h
      exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
    refine ⟨?_, ?_⟩
    · rintro rfl; exact hne hpx
    · rintro rfl; exact hne (dvd_neg.mp hpx)
  · rintro ⟨h1, h2⟩
    have habs : x.natAbs ≠ 1 := by
      intro h
      rcases (Int.natAbs_eq_iff (a := x)).mp h with h' | h'
      · exact h1 (by simpa using h')
      · exact h2 (by simpa using h')
    refine ⟨Nat.minFac x.natAbs, (hS _).1 (Nat.minFac_prime habs), ?_⟩
    exact Int.ofNat_dvd_left.mpr (Nat.minFac_dvd _)

end Furst

section
attribute [local instance] Furst.topology

theorem F : Claim := by
  rintro ⟨S, hS⟩
  have hclosed : IsClosed (⋃ p ∈ S, {x : ℤ | (p : ℤ) ∣ x}) :=
    isClosed_biUnion_finset fun p hp =>
      Furst.isClosed_multiples p (by exact_mod_cast ((hS p).2 hp).pos)
  rw [Furst.union_multiples S hS] at hclosed
  have hcompl : ({x : ℤ | x ≠ 1 ∧ x ≠ -1})ᶜ = ({1, -1} : Set ℤ) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_and_or, not_not]
  have hopen : IsOpen ({1, -1} : Set ℤ) := hcompl ▸ hclosed.isOpen_compl
  exact Furst.infinite_of_open hopen ⟨1, by simp⟩ (Set.toFinite _)
end
-- @end

-- @proof primes/Eu
theorem Eu : Claim := by
  rintro ⟨S, hS⟩
  apply Nat.Primes.not_summable_one_div
  have hfin : Set.Finite {p : ℕ | p.Prime} := S.finite_toSet.subset fun p hp => (hS p).1 hp
  have : Finite Nat.Primes := hfin.to_subtype
  exact Summable.of_finite
-- @end

end PD.Primes
