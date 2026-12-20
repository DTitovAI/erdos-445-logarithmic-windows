import Mathlib

namespace Erdos445Research.RationalWindows

open Finset

/-- A reduced denominator carrying one auxiliary prime cannot occur at another probe. -/
theorem separate_probe {q r s d : ℕ} (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r)
    (hs : 0 < s) (hsq : s < q) (hqd : q ∣ d) (hd : d ∣ s*r) : False := by
  rcases hq.dvd_mul.mp (hqd.trans hd) with hqs | hqr
  · exact (not_le_of_gt hsq) (Nat.le_of_dvd hs hqs)
  · exact hne ((Nat.prime_dvd_prime_iff_eq hq hr).mp hqr)

/-- Two distinct auxiliary primes larger than the multiplier give different first lifts. -/
theorem distinct_first_lifts {q r s t : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hne : q ≠ r) (ht : 0 < t) (htq : t < q) : s*q ≠ t*r := by
  intro eq
  apply separate_probe hq hr hne ht htq (dvd_refl q)
  exact eq ▸ dvd_mul_left q s

/-- A prime on the long cofactor gives multiplicity one even if the short factor is composite. -/
theorem large_prime_factor_unique {d₁ d₂ n₁ n₂ : ℕ} (h₁ : d₁.Prime) (h₂ : d₂.Prime)
    (hn₂ : 0 < n₂) (hlong : n₂ < d₁) (heq : d₁*n₁ = d₂*n₂) :
    d₁ = d₂ ∧ n₁ = n₂ := by
  have dvd : d₁ ∣ d₂*n₂ := heq ▸ dvd_mul_right d₁ n₁
  have same : d₁ = d₂ := by
    rcases h₁.dvd_mul.mp dvd with h | h
    · exact (Nat.prime_dvd_prime_iff_eq h₁ h₂).mp h
    · exact False.elim ((not_le_of_gt hlong) (Nat.le_of_dvd hn₂ h))
  subst d₂
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left h₁.pos heq⟩

/-- Subtracting the average minimizes the sum of squared residuals. -/
theorem mean_square_projection {ι : Type*} (S : Finset ι) (v : ι → ℝ)
    {m c : ℝ} (hm : (∑ t ∈ S, v t) = (S.card : ℝ)*m) :
    (∑ t ∈ S, (v t-m)^2) ≤ ∑ t ∈ S, (v t-c)^2 := by
  have decomp : (∑ t ∈ S, (v t-c)^2) =
      (∑ t ∈ S, (v t-m)^2) + (S.card : ℝ)*(m-c)^2 := by
    have hzero : (∑ t ∈ S, (v t-m)) = 0 := by
      rw [sum_sub_distrib, hm]
      simp
    calc
      (∑ t ∈ S, (v t-c)^2) =
          ∑ t ∈ S, ((v t-m)^2 + (v t-m)*(2*(m-c)) + (m-c)^2) := by
            apply sum_congr rfl
            intro t _
            ring
      _ = _ := by
        simp only [sum_add_distrib, ← sum_mul, hzero, zero_mul, add_zero,
          sum_const, nsmul_eq_mul]
  rw [decomp]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

/-- CRT centering for each small-modulus fiber kills every coefficient constant on that fiber. -/
theorem centered_fiber {ι κ : Type*} [Fintype ι] [Fintype κ]
    (G : ι → κ → ℂ) (w : ι → ℂ) (h : ∀ a, ∑ b, G a b = 0) :
    ∑ a, ∑ b, w a * G a b = 0 := by
  simp only [← mul_sum, h, mul_zero, sum_const_zero]

/-- The three numerical exponent identities used in the elementary theorem. -/
theorem elementary_budget :
    (2:ℚ)/7*(8/11-1/2)=5/77 ∧
    (3:ℚ)/2-8/11+(7:ℚ)/(2*16)=349/352 ∧
    (8:ℚ)/11-1/2-3/(2*16)=47/352 ∧
    (3:ℚ)/22-5/77=1/14 := by norm_num

/-- Comparison of the new logarithmic-scale coefficient to the one in the preprint. -/
theorem logarithmic_scale_coefficient :
    (1:ℚ)/10^20 < 1/(400*102400*10^6) := by norm_num

/-- Compatible distinct short residues force coprime rough moduli (the off-diagonal of (24)). -/
theorem rough_common_modulus {B m n u v : ℕ} (hu : 0 < u) (hm : m ≤ B) (hn : n ≤ B)
    (hne : m ≠ n) (rough : ∀ ℓ, ℓ.Prime → ℓ ∣ u → B < ℓ)
    (compatible : Nat.ModEq (Nat.gcd u v) m n) : Nat.Coprime u v := by
  by_contra bad
  change Nat.gcd u v ≠ 1 at bad
  let g := Nat.gcd u v
  have hprime : g.minFac.Prime := Nat.minFac_prime bad
  have hdiv : g.minFac ∣ g := Nat.minFac_dvd _
  have hlarge : B < g.minFac := rough _ hprime (hdiv.trans (Nat.gcd_dvd_left _ _))
  have hpos : 0 < g := Nat.gcd_pos_of_pos_left v hu
  have bound : B < g := hlarge.trans_le (Nat.le_of_dvd hpos hdiv)
  exact hne (compatible.eq_of_lt_of_lt (hm.trans_lt bound) (hn.trans_lt bound))

/-- The mixed diagonal when the right-hand side of the congruence is a negative square. -/
theorem square_numerators {a b k j : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hk : 0 < k) (hj : 0 < j) (heq : k^2*b = j^2*a) : a = b ∧ k = j := by
  have hab : a = b := by
    by_contra hne
    have v := congrArg (fun t : ℕ => t.factorization a) heq
    change (k^2*b).factorization a = (j^2*a).factorization a at v
    rw [Nat.factorization_mul (pow_ne_zero _ hk.ne') hb.ne_zero,
      Nat.factorization_mul (pow_ne_zero _ hj.ne') ha.ne_zero,
      Nat.factorization_pow, Nat.factorization_pow] at v
    simp [ha.factorization, hb.factorization, hne, two_nsmul] at v
    omega
  subst b
  have hk2 : k^2 = j^2 := Nat.eq_of_mul_eq_mul_right ha.pos heq
  exact ⟨rfl, by nlinarith⟩

/-- Exponents and finite constants of the two jointly grouped estimates. -/
theorem joint_dispersion_budget :
    let ρ : ℚ := 1/1000000
    let c : ℚ := 8/11
    let s₁ : ℚ := 1/250-ρ
    let s₂ : ℚ := 1/132-ρ
    1/650 < 4*c*s₁-(5-4*s₁)/500 ∧
    1/500 < 4*c*s₂-(5-4*s₂)/250 ∧
    1/84 < 3*s₁ ∧ 1/45 < 3*s₂ ∧
    2/10^14 < 60*ρ/(2700*100*100^2) ∧
    (9:ℚ)/10^15 < 1/10^14 - 120*400/10^20 ∧
    5*(1-c)/(4*(1+c)) = 15/76 ∧ (1-c)/(1+c) = 3/19 := by
  norm_num

/-- Checking the four terms in Pascadi's (5.2) throughout the short-prime range. -/
theorem new_dispersion_terms {ν α : ℚ} (h₁ : 1/65 ≤ ν) (h₂ : ν ≤ 1/63)
    (hα : α ≤ 1/2) :
    α-38*ν < 0 ∧ 1/2-34*ν < 0 ∧ 2*ν+α/2-1/2 ≤ -ν ∧
    27*ν/4-1/8 ≤ -ν ∧ 1/132 < ν/2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Exponents from Fouvry (1987), just after (4.6), and the corrected BFI Lemma 2.1. -/
theorem published_dispersion_terms {ν α q : ℚ}
    (low : 97/1000 ≤ ν) (high : ν ≤ 49/500) (num : α ≤ 1/50)
    (den : 1/2 - 2/1000000 ≤ q) :
    -(ν/2) < -4/83 ∧ α/4+3*ν/2-q/2 < -4/83 ∧ α/8+3*ν/4-q/4 < -4/83 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem fouvry_terms {ν : ℚ} (lo : 1/17 ≤ ν) (hi : ν ≤ 1/16) :
    -(ν/2) < -2/70 ∧ -1/8+3*ν/2 < -2/70 := by
  constructor <;> linarith

theorem spectral_exception_budget :
    let ρ : ℚ := 1/1000000
    let σ : ℚ := 2/83 - ρ
    let c : ℚ := 8/11
    3*σ > 1/14 ∧ 4*c*σ-(5-4*σ)/70 > 1/25000 ∧
    4*c*σ-(5-4*σ)/73 > 1/350 ∧ 2/70 < 2*c/50 ∧
    2*c-1-2*(c+1/70)*(979/10000+ρ) > 0 ∧
    (10*ρ/(36*12*300*100^2))/2 - 120*400/10^20 > 3/10^15 ∧
    3*(1/70-ρ) > 1/24 ∧ 4*c*(1/70-ρ)-(5-4*(1/70-ρ))/125 > 1/500 := by
  norm_num

theorem optimized_spectral_exponents (y a : ℚ) :
    let n := (y-a)/10;
    -(n/2) = -(y-a)/20 ∧ a/8+3*n/4-y/8 = -(y-a)/20 ∧
    a/4+3*n/2-y/4 = -(y-a)/10 := by
  dsimp
  constructor
  · ring
  constructor <;> ring

/-- Coincident sums of two positive rational reciprocals give a factorization of (B²). -/
theorem two_reciprocal_factorization {A B x y : ℤ} (h : A*x*y = B*(x+y)) :
    (A*x-B)*(A*y-B) = B^2 := by
  linear_combination A*h

/-- Two neighboring frequency differences give a determinant divisible by their modulus. -/
theorem probe_determinant {a v t₁ t₂ w₁ w₂ : ℤ}
    (h₁ : v ∣ a*t₁-w₁) (h₂ : v ∣ a*t₂-w₂) :
    v ∣ t₁*w₂-t₂*w₁ := by
  obtain ⟨j₁,h₁⟩ := h₁
  obtain ⟨j₂,h₂⟩ := h₂
  refine ⟨t₂*j₁-t₁*j₂, ?_⟩
  linear_combination t₂*h₁ - t₁*h₂

/-- A hit in a class with principal mass at most one half has a definite squared discrepancy. -/
theorem hit_square_lower {x v : ℝ} (hx : 1 ≤ x) (hv : v ≤ 1/2) :
    x/4 ≤ (x-v)^2 := by
  have hx' : 0 ≤ x := by linarith
  have h₁ : 0 ≤ x/2-v := by linarith
  have h₂ : 0 ≤ x-v+x/2 := by linarith
  nlinarith [mul_nonneg hx' (sub_nonneg.mpr hx), mul_nonneg h₁ h₂]

/-- Budgets for both the simultaneous and the preselected irrational centers in §§12–13. -/
theorem sparse_probe_budget :
    let c : ℚ := 8/11
    let θ : ℚ := (1-c)/2
    3/2-c+3/14 = 76/77 ∧ c-1/2-1/14 = 12/77 ∧
    (c-1/2)/3 = 5/66 ∧ (7*c-5)/4 = 1/44 ∧
    (3*c-2)/4 = 1/22 ∧ c-1/2-θ = 1/11 ∧
    3*θ-(c-1/2) = 2/11 ∧ 1-c-c/10 = 1/5 ∧
    c/(4*(1+c)) = 2/19 := by
  norm_num

/-- A fixed convergent stays within the proved range down to the cutoff for (20.7). -/
theorem convergent_scale_budget (c : ℚ) (lo : 2/3 < c) (hi : c < 3/4) :
    let η := (3*c-2)/4
    let θ := (1-c)/2
    0 < η ∧ θ < (1-η)/6 ∧ 1/6 < c-1/2 ∧
    3/2-c+θ = 1-2*η ∧ 3/4+3*θ/2 = 1-η ∧ η < 1 := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- From any point of an interval, one orientation works simultaneously for all
    offsets up to half its length, including the interval endpoints. -/
theorem contained_fraction_side {left right r : ℝ} (hl : left ≤ r) (hr : r ≤ right) :
    (∀ d : ℝ, 0 ≤ d → d ≤ (right-left)/2 → r+d ∈ Set.Icc left right) ∨
    (∀ d : ℝ, 0 ≤ d → d ≤ (right-left)/2 → r-d ∈ Set.Icc left right) := by
  by_cases hm : 2*r ≤ left+right
  · left
    intro d hd hmax
    constructor <;> linarith
  · right
    intro d hd hmax
    constructor <;> linarith

end Erdos445Research.RationalWindows
