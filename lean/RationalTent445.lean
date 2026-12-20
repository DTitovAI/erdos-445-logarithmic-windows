import Mathlib

namespace Erdos445Research.RationalTent

/-- Integer coordinate of a residue near the real center b*p/q. -/
def lift (p q b x : ℤ) : ℤ := q * x - b * p

theorem lift_mod_q (p q b x : ℤ) : lift p q b x ≡ -(b*p) [ZMOD q] := by
  rw [Int.modEq_iff_dvd]
  exact ⟨-x, by unfold lift; ring⟩

theorem product_mod_p (p q b x y : ℤ) :
    lift p q b x * lift p q b y ≡ q^2 * (x*y) [ZMOD p] := by
  rw [Int.modEq_iff_dvd]
  exact ⟨b * (q*(x+y) - b*p), by unfold lift; ring⟩

theorem inverse_iff (p q b x y : ℤ) (coprime : IsCoprime p q) :
    lift p q b x * lift p q b y ≡ q^2 [ZMOD p] ↔ x*y ≡ 1 [ZMOD p] := by
  have base := product_mod_p p q b x y
  constructor
  · intro h
    have hm := base.symm.trans h
    rw [Int.modEq_iff_dvd] at hm ⊢
    apply coprime.dvd_of_dvd_mul_left
    apply coprime.dvd_of_dvd_mul_left
    rw [show q*(q*(1-x*y)) = q^2-q^2*(x*y) by ring]
    exact hm
  · intro h
    exact base.trans (by simpa using Int.ModEq.mul_left (q^2) h)

/-- This formula fixes the residue of the level (u*v-q^2)/p modulo q. -/
theorem level (p q b x y k : ℤ) (h : x*y = 1 + p*k) :
    lift p q b x * lift p q b y = q^2 + p*(b^2*p + q*(q*k-b*(x+y))) := by
  unfold lift
  linear_combination q^2 * h

theorem level_mod_q (p q b x y k : ℤ) :
    b^2*p + q*(q*k-b*(x+y)) ≡ b^2*p [ZMOD q] := by
  rw [Int.modEq_iff_dvd]
  exact ⟨-(q*k-b*(x+y)), by ring⟩

theorem lift_distance (p q b x z : ℤ) (hq : 0 ≤ q) :
    |lift p q b x - lift p q b z| = q*|x-z| := by
  rw [show lift p q b x - lift p q b z = q*(x-z) by unfold lift; ring,
    abs_mul, abs_of_nonneg hq]

theorem window_iff (p q b u z L : ℤ) (hq : 0 < q) :
    (u ≡ -(b*p) [ZMOD q] ∧ |u - lift p q b z| < q*L) ↔
      ∃ x : ℤ, u = lift p q b x ∧ |x-z| < L := by
  constructor
  · rintro ⟨hc, hw⟩
    obtain ⟨j, hj⟩ := Int.modEq_iff_dvd.mp hc
    have hu : u = lift p q b (-j) := by
      unfold lift
      linear_combination -hj
    rw [hu, lift_distance p q b (-j) z hq.le] at hw
    exact ⟨-j, hu, lt_of_mul_lt_mul_left hw hq.le⟩
  · rintro ⟨x, rfl, hx⟩
    exact ⟨lift_mod_q p q b x, by
      rw [lift_distance p q b x z hq.le]
      exact mul_lt_mul_of_pos_left hx hq⟩

end Erdos445Research.RationalTent

namespace Erdos445Research.FiniteOrbit

open Finset

variable {M : Type*} [CommMonoid M] [Fintype M] [Fintype Mˣ]

/-- Average on the orbit that preserves the product of the two coordinates. -/
noncomputable def orbitMean (f : M → M → ℂ) (a b : M) : ℂ :=
  (∑ s : Mˣ, f ((s : M)*a) (((s⁻¹ : Mˣ) : M)*b)) / Fintype.card Mˣ

omit [Fintype M] in
theorem orbitMean_invariant (f : M → M → ℂ) (a b : M) (s : Mˣ) :
    orbitMean f ((s : M)*a) (((s⁻¹ : Mˣ) : M)*b) = orbitMean f a b := by
  unfold orbitMean
  congr 1
  let H := fun r : Mˣ => f ((r : M)*a) (((r⁻¹ : Mˣ) : M)*b)
  calc
    _ = ∑ r : Mˣ, H (r*s) := by
      apply sum_congr rfl
      intro r _
      simp [H, mul_assoc, mul_left_comm, mul_comm]
    _ = ∑ r : Mˣ, H r := Equiv.sum_comp (Equiv.mulRight s) H

omit [Fintype M] in
theorem residual_centered (f : M → M → ℂ) (a b : M) :
    (∑ s : Mˣ, (f ((s : M)*a) (((s⁻¹ : Mˣ) : M)*b) -
      orbitMean f ((s : M)*a) (((s⁻¹ : Mˣ) : M)*b))) = 0 := by
  simp_rw [orbitMean_invariant]
  rw [sum_sub_distrib]
  simp [orbitMean, nsmul_eq_mul, Fintype.card_ne_zero, mul_div_cancel₀]

/-- For fixed j and g in (B2) the primed factor depends on i,k only
    through i*k. This argument includes nonunits i and k. -/
theorem centered_product_sum (R : M → M → ℂ) (A B : M) (w : M → ℂ)
    (hR : ∀ a b, (∑ s : Mˣ, R ((s : M)*a) (((s⁻¹ : Mˣ) : M)*b)) = 0) :
    (∑ z : M × M, R (A*z.1) (B*z.2) * w (z.1*z.2)) = 0 := by
  let H := fun z : M × M => R (A*z.1) (B*z.2) * w (z.1*z.2)
  let G := fun (s : Mˣ) (z : M × M) =>
    R ((s : M)*(A*z.1)) (((s⁻¹ : Mˣ) : M)*(B*z.2)) * w (z.1*z.2)
  have perm (s : Mˣ) : (∑ z : M × M, G s z) = ∑ z : M × M, H z := by
    let E := s.mulLeft.prodCongr (s⁻¹).mulLeft
    calc
      _ = ∑ z : M × M, H (E z) := by
        apply sum_congr rfl
        rintro ⟨i,k⟩ _
        change R ((s : M)*(A*i)) (((s⁻¹ : Mˣ) : M)*(B*k)) * w (i*k) =
          R (A*((s : M)*i)) (B*(((s⁻¹ : Mˣ) : M)*k)) *
          w (((s : M)*i)*(((s⁻¹ : Mˣ) : M)*k))
        simp [mul_assoc, mul_left_comm, mul_comm]
      _ = _ := E.sum_comp H
  have hz : (Fintype.card Mˣ : ℂ) * (∑ z : M × M, H z) = 0 := calc
    _ = ∑ s : Mˣ, ∑ z : M × M, G s z := by simp [perm, nsmul_eq_mul]
    _ = ∑ z : M × M, ∑ s : Mˣ, G s z := sum_comm
    _ = 0 := by
      apply sum_eq_zero
      intro z _
      simp only [G, ← sum_mul, hR, zero_mul]
  exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

end Erdos445Research.FiniteOrbit

namespace Erdos445Research.RationalTent

/-- A factorization of one admissible level gives an inverse pair in the open tent. -/
theorem divisor_certificate (p q b z L u v k : ℤ) (hq : 0 < q)
    (coprime : IsCoprime p q) (hu : u ≡ -(b*p) [ZMOD q])
    (hv : v ≡ -(b*p) [ZMOD q]) (fact : u*v=q^2+k*p)
    (wu : |u-lift p q b z| < q*L) (wv : |v-lift p q b z| < q*L) :
    ∃ x y : ℤ, |x-z| < L ∧ |y-z| < L ∧ x*y ≡ 1 [ZMOD p] := by
  obtain ⟨x, hx, wx⟩ := (window_iff p q b u z L hq).mp ⟨hu, wu⟩
  obtain ⟨y, hy, wy⟩ := (window_iff p q b v z L hq).mp ⟨hv, wv⟩
  refine ⟨x, y, wx, wy, (inverse_iff p q b x y coprime).mp ?_⟩
  rw [← hx, ← hy, Int.modEq_iff_dvd, fact]
  exact ⟨-k, by ring⟩

/-- The positive-factor part of the smooth-level criterion (C4). -/
theorem smooth_iff_balanced (n M : ℕ) (hn : 0 < n) (hM : 1 ≤ M)
    (size : n^2 ≤ M^3) :
    (∀ s : ℕ, s.Prime → s ∣ n → s ≤ M) ↔
      ∃ u v : ℕ, u*v = n ∧ u ≤ M ∧ v ≤ M := by
  constructor
  · intro smooth
    let d := Nat.findGreatest (fun i => i ∣ n) M
    have hd : 0 < d := Nat.le_findGreatest (P := fun i => i ∣ n) hM (one_dvd n)
    have hbound : d ≤ M := Nat.findGreatest_le M
    obtain ⟨t, ht⟩ := Nat.findGreatest_spec (P := fun i => i ∣ n) hM (one_dvd n)
    change n = d*t at ht
    by_cases htM : t ≤ M
    · exact ⟨d, t, ht.symm, hbound, htM⟩
    have ht1 : t ≠ 1 := by omega
    let s := t.minFac
    have hprime : s.Prime := Nat.minFac_prime ht1
    obtain ⟨k, hk⟩ := Nat.minFac_dvd t
    change t = s*k at hk
    have hfactor : s ∣ n := ⟨d*k, by rw [ht, hk]; ring⟩
    have hsM := smooth s hprime hfactor
    have hk1 : 1 < k := by
      by_contra! h
      interval_cases k <;> simp_all
    have maximal (x : ℕ) (hx : x ∣ n) (greater : d < x) : M < x := by
      by_contra! h
      exact (Nat.not_lt_of_ge (Nat.le_findGreatest h hx)) greater
    have hds : M < d*s := maximal (d*s) ⟨k, by rw [ht, hk]; ring⟩ (by
      simpa using Nat.mul_lt_mul_of_pos_left hprime.one_lt hd)
    have hdk : M < d*k := maximal (d*k) ⟨s, by rw [ht, hk]; ring⟩ (by
      simpa using Nat.mul_lt_mul_of_pos_left hk1 hd)
    have impossible : M^3 < n^2 := calc
      M^3 = M*M*M := by ring
      _ < (d*s)*(d*k)*t := by
        gcongr
        omega
      _ = n^2 := by rw [ht, hk]; ring
    exact absurd impossible (not_lt_of_ge size)
  · rintro ⟨u, v, huv, hu, hv⟩ s hprime hdiv
    have hupos : 0 < u := by by_contra! h; simp_all
    have hvpos : 0 < v := by by_contra! h; simp_all
    rw [← huv] at hdiv
    rcases (hprime.dvd_mul).mp hdiv with h | h
    · exact (Nat.le_of_dvd hupos h).trans hu
    · exact (Nat.le_of_dvd hvpos h).trans hv

/-- The centered discrepancy on the residue classes selected by CRT in (C7)
    is bounded by the discrepancy over all reduced residue classes. -/
theorem fiber_variance_le {ι : Type*} (s t : Finset ι) (hst : s ⊆ t)
    (y : ι → ℝ) (a b : ℝ) (centered : (∑ i ∈ s, (y i-a)) = 0) :
    (∑ i ∈ s, (y i-a)^2) ≤ ∑ i ∈ t, (y i-b)^2 := by
  have identity : (∑ i ∈ s, (y i-b)^2) =
      (∑ i ∈ s, (y i-a)^2) + (s.card : ℝ)*(a-b)^2 := calc
    _ = ∑ i ∈ s, ((y i-a)^2 + (y i-a)*(2*(a-b)) + (a-b)^2) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      simp [Finset.sum_add_distrib, ← Finset.sum_mul, centered, nsmul_eq_mul]
  calc
    _ ≤ ∑ i ∈ s, (y i-b)^2 := by
      rw [identity]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hst (fun _ _ _ => sq_nonneg _)

/-- Grouping the products p*d in (C8) gives a one-bounded coefficient. -/
theorem prime_factorization_unique {p p' d d' : ℕ} (hp : p.Prime)
    (hp' : p'.Prime) (hd' : 0 < d') (hsmall : d' < p)
    (h : p*d = p'*d') : p = p' ∧ d = d' := by
  have hdiv : p ∣ p'*d' := ⟨d, h.symm⟩
  rcases hp.dvd_mul.mp hdiv with hfactor | hfactor
  · have heq := (Nat.prime_dvd_prime_iff_eq hp hp').mp hfactor
    subst p'
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hp.pos h⟩
  · exact False.elim ((Nat.not_le_of_lt hsmall) (Nat.le_of_dvd hd' hfactor))

/-- A common divisor coprime to p of two lifted levels divides their separation. -/
theorem common_divisor_of_levels {p q s l m : ℤ} (cop : IsCoprime s p)
    (hl : s ∣ q^2+l*p) (hm : s ∣ q^2+m*p) : s ∣ l-m := by
  have h := dvd_sub hl hm
  rw [show (q^2+l*p)-(q^2+m*p) = p*(l-m) by ring] at h
  exact cop.dvd_of_dvd_mul_left h

/-- Every window of 2*d-1 integers includes one full bin of a periodic
    partition whose successive endpoints are at most d apart. -/
theorem next_bin_inside {a b c start d : ℤ} (hd : 0 < d)
    (ha : a ≤ start) (hb : start ≤ b) (first : b-a ≤ d) (second : c-b ≤ d) :
    (start ≤ a ∧ b ≤ start+2*d-1) ∨ (start ≤ b ∧ c ≤ start+2*d-1) := by
  by_cases h : start = a
  · left
    omega
  · right
    omega

/-- Strict inequalities between the exponents in the four Type II conditions
    for the prime-factor construction (C7). -/
theorem dispersion_exponents_C7 :
    (3/10 : ℚ) < 1/3-1/1000 ∧ (29/30 : ℚ) < 1-8/1000 ∧
    (4/3 : ℚ) < 2-15/1000 ∧ (71/48 : ℚ) < 2-15/1000 := by
  norm_num

/-- The fourth budget includes the exceptional spectrum parameter 7/32.
    The fractional bounds also hold with the shorter level in the 8/11 case. -/
theorem dispersion_exponents_C8 :
    (293/1000 : ℚ) < 300/1000-1/1000 ∧
    (2*315/1000 + 103/1000 + 2*108/1000 : ℚ) < 1-8/1000 ∧
    (315/1000 + 1/2 + 4*103/1000 + 108/1000 : ℚ) < 2-15/1000 ∧
    (315/1000 + 1/2 + 4*103/1000 + 108/1000 +
      2*(7/32)*(315/1000+108/1000-101/1000) : ℚ) < 2-15/1000 := by
  norm_num

/-- The CRT identifies all reduced residue classes, including when a modulus is one. -/
noncomputable def crtUnits {s k : ℕ} (cop : s.Coprime k) :
    (ZMod (s*k))ˣ ≃ (ZMod s)ˣ × (ZMod k)ˣ :=
  ((Units.mapEquiv (ZMod.chineseRemainder cop).toMulEquiv).trans .prodUnits).toEquiv

noncomputable def classMean {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ :=
  (∑ i, f i) / Fintype.card ι

private theorem sum_centered_classes {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    (∑ i, (f i - classMean f)) = 0 := by
  classical
  have h : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, classMean]
  field_simp
  ring

/-- The residue-class variance after imposing one fixed unit class modulo k
    is bounded by the unrestricted variance modulo s*k. Both centers are
    the actual means over units. The equivalence supplies the CRT bijection. -/
theorem crt_class_variance_le {s k : ℕ} [NeZero s] [NeZero k] (cop : s.Coprime k)
    (j : (ZMod k)ˣ) (mass : (ZMod (s*k))ˣ → ℝ) :
    let row := fun i : (ZMod s)ˣ => mass ((crtUnits cop).symm (i,j))
    (∑ i, (row i - classMean row)^2) ≤ ∑ t, (mass t - classMean mass)^2 := by
  classical
  dsimp only
  let E := crtUnits cop
  let f := fun (v : (ZMod s)ˣ × (ZMod k)ˣ) => mass (E.symm v)
  let row := fun i : (ZMod s)ˣ => f (i,j)
  let g := fun t : (ZMod (s*k))ˣ => (mass t - classMean mass)^2
  change (∑ i, (row i - classMean row)^2) ≤ ∑ t, g t
  calc
    _ ≤ ∑ i, (row i - classMean mass)^2 :=
      fiber_variance_le Finset.univ Finset.univ (by rfl) row _ _ (sum_centered_classes row)
    _ ≤ ∑ i : (ZMod s)ˣ, ∑ l : (ZMod k)ˣ, g (E.symm (i,l)) := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.single_le_sum (f := fun l : (ZMod k)ˣ => g (E.symm (i,l)))
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    _ = ∑ v : (ZMod s)ˣ × (ZMod k)ˣ, g (E.symm v) :=
      (Fintype.sum_prod_type (fun v : (ZMod s)ˣ × (ZMod k)ˣ => g (E.symm v))).symm
    _ = ∑ t, g t := E.symm.sum_comp g

/-- Equality to the CRT lift of two unit classes is exactly the pair of
    congruences for an ordinary integer sample. -/
theorem nat_cast_crt_unit_iff {s k : ℕ} (cop : s.Coprime k)
    (n : ℕ) (i : (ZMod s)ˣ) (j : (ZMod k)ˣ) :
    ((n : ZMod (s*k)) = ↑((crtUnits cop).symm (i,j))) ↔
      ((n : ZMod s) = ↑i ∧ (n : ZMod k) = ↑j) := by
  let e := ZMod.chineseRemainder cop
  have lift_eq : e (↑((crtUnits cop).symm (i,j))) = (↑i, ↑j) := by
    have h := (crtUnits cop).apply_symm_apply (i,j)
    apply Prod.ext
    · exact congrArg (fun v : (ZMod s)ˣ × (ZMod k)ˣ => (v.1 : ZMod s)) h
    · exact congrArg (fun v : (ZMod s)ˣ × (ZMod k)ˣ => (v.2 : ZMod k)) h
  rw [← e.injective.eq_iff, lift_eq, map_natCast]
  exact Prod.mk.injEq .. |>.to_iff

/-- A finite histogram at a reduced residue class of m. -/
noncomputable def unitMass (T : Finset ℕ) (w : ℕ → ℝ) (m : ℕ) (i : (ZMod m)ˣ) : ℝ :=
  ∑ n ∈ T, if (n : ZMod m) = i then w n else 0

/-- Inequality V_s(alpha 1_(n=j mod k)) <= V_(s*k)(alpha) for any
    finite set of integer samples and real weights; no centering premise. -/
theorem integer_class_variance_le {s k : ℕ} [NeZero s] [NeZero k]
    (cop : s.Coprime k) (j : (ZMod k)ˣ) (T : Finset ℕ) (w : ℕ → ℝ) :
    let selected := unitMass T (fun n => if (n : ZMod k) = ↑j then w n else 0) s
    let full := unitMass T w (s*k)
    (∑ i, (selected i - classMean selected)^2) ≤
      ∑ i, (full i - classMean full)^2 := by
  classical
  have entry (i : (ZMod s)ˣ) :
      unitMass T (fun n => if (n : ZMod k) = ↑j then w n else 0) s i =
        unitMass T w (s*k) ((crtUnits cop).symm (i,j)) := by
    unfold unitMass
    apply Finset.sum_congr rfl
    intro n _
    by_cases hi : (n : ZMod s) = ↑i <;> by_cases hj : (n : ZMod k) = ↑j <;>
      simp [nat_cast_crt_unit_iff cop, hi, hj]
  dsimp only
  simpa only [funext entry] using
    (crt_class_variance_le cop j (unitMass T w (s*k)))

/-- Retaining only the multiples s*k in the unrestricted variance sum
    incurs no multiplicity factor. The summands may include divisor weights. -/
theorem sum_over_crt_moduli_le {k : ℕ} (hk : 0 < k) (S T : Finset ℕ)
    (small large : ℕ → ℝ) (bound : ∀ s ∈ S, small s ≤ large (s*k))
    (included : ∀ s ∈ S, s*k ∈ T) (nonneg : ∀ n ∈ T, 0 ≤ large n) :
    (∑ s ∈ S, small s) ≤ ∑ n ∈ T, large n := by
  classical
  calc
    _ ≤ ∑ s ∈ S, large (s*k) := Finset.sum_le_sum bound
    _ = ∑ n ∈ S.image (·*k), large n := by
      symm
      apply Finset.sum_image
      intro s _ t _ h
      exact Nat.eq_of_mul_eq_mul_right hk h
    _ ≤ ∑ n ∈ T, large n := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hn
        exact included s hs
      · intro n hn _
        exact nonneg n hn

/-- Exceptional sets can be selected after the per-prime counts are known.
    Only a signed discrepancy bound for the selected set is needed. -/
theorem exceptional_count_from_signed_error {ι : Type*} (E : Finset ι)
    (actual expected : ι → ℝ) (threshold error : ℝ)
    (gap : ∀ i ∈ E, threshold ≤ expected i - actual i)
    (dispersion : |∑ i ∈ E, (actual i - expected i)| ≤ error) :
    (E.card : ℝ)*threshold ≤ error := by
  calc
    _ = ∑ _i ∈ E, threshold := by simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ E, (expected i - actual i) := Finset.sum_le_sum gap
    _ = -(∑ i ∈ E, (actual i - expected i)) := by
      simp only [Finset.sum_sub_distrib]
      ring
    _ ≤ |∑ i ∈ E, (actual i - expected i)| := neg_le_abs _
    _ ≤ error := dispersion

/-- Exact strict margin for the small prime in Fouvry--Tenenbaum (4.12). -/
theorem unbalanced_dispersion_budget :
    (17/36 - (11/12)*(1/2) : ℚ) = 1/72 ∧
    (1/72 - 1/1000 - 1/100 : ℚ) = 13/4500 ∧
    (0 : ℚ) < 13/4500 := by norm_num

/-- Changing an integer representative by any number of full periods keeps
    the lifted coordinate when the rational numerator is adjusted with it. -/
theorem lift_period (p q h x j : ℤ) :
    lift p q (h+q*j) (x+p*j) = lift p q h x := by
  unfold lift
  ring

/-- A zero displacement at a reduced rational center forces denominator one.
    The center and its numerator may have arbitrary signs. -/
theorem zero_lift_reduced_denominator {p q : ℕ} {h z : ℤ}
    (hp : p.Prime) (hq : q < p) (cop : IsCoprime (q : ℤ) h)
    (center : lift p q h z = 0) : q = 1 := by
  have hdiv : (q : ℤ) ∣ h*(p : ℤ) := ⟨z, (sub_eq_zero.mp center).symm⟩
  have divp : (q : ℤ) ∣ (p : ℤ) := cop.dvd_of_dvd_mul_left hdiv
  have hnat : q ∣ p := by exact_mod_cast divp
  rcases (Nat.dvd_prime hp).mp hnat with one | equal
  · exact one
  · omega

/-- Distinct lifted coordinates separated by less than a period give distinct
    residue classes, also for the negatively oriented side of the window. -/
theorem distinct_residues_of_lifts {p q h x y : ℤ}
    (different : lift p q h x ≠ lift p q h y)
    (near : |lift p q h x - lift p q h y| < p) : ¬ x ≡ y [ZMOD p] := by
  intro eqxy
  have modlift : lift p q h y ≡ lift p q h x [ZMOD p] :=
    Int.ModEq.sub_right (h*p) (Int.ModEq.mul_left q eqxy.symm)
  exact different (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd
    (Int.modEq_iff_dvd.mp modlift) near))

/-- In the new certificate box, the two divisors lie strictly on opposite
    sides of U. The hypotheses are precisely the product and shell bounds. -/
theorem separated_divisor_box {U η u v level square : ℝ}
    (hU : 0 < U) (positive : 0 < η) (tiny : η ≤ 1/1000)
    (ubot : (1+6*η)*U < u) (utop : u ≤ (1+7*η)*U)
    (lbot : U^2 < level) (ltop : level ≤ (1+η)^2*U^2)
    (sqnonneg : 0 ≤ square) (sqsmall : square < 3*η*U^2)
    (factor : u*v = square+level) :
    U/(1+7*η) < v ∧ v < U ∧ U < u := by
  have uU : U < u := by nlinarith [mul_pos positive hU]
  have upos : 0 < u := hU.trans uU
  have lower_prod : U*U < u*v := by nlinarith
  have vpos : 0 < v := by
    by_contra! vneg
    nlinarith [mul_nonpos_of_nonneg_of_nonpos upos.le vneg, sq_nonneg U]
  have lower : U*U < U*(v*(1+7*η)) := by
    calc U*U < u*v := lower_prod
         _ ≤ ((1+7*η)*U)*v := mul_le_mul_of_nonneg_right utop vpos.le
         _ = U*(v*(1+7*η)) := by ring
  have coeff : (1+η)^2+3*η < 1+6*η := by
    nlinarith [mul_pos positive (show 0 < 1-η by linarith)]
  have upper : u*v < u*U := by
    calc u*v < ((1+η)^2+3*η)*U^2 := by nlinarith
         _ < (1+6*η)*U^2 := mul_lt_mul_of_pos_right coeff (sq_pos_of_pos hU)
         _ < u*U := by nlinarith [mul_lt_mul_of_pos_right ubot hU]
  exact ⟨(div_lt_iff₀ (by positivity)).mpr (lt_of_mul_lt_mul_left lower hU.le),
    lt_of_mul_lt_mul_left upper upos.le, uU⟩

/-- Reducing the certificate modulo the rational denominator fixes the second
    divisor class. The unit s is the signed factor −σ and may have either sign. -/
theorem complementary_divisor_class {k : ℕ} (s h b j : (ZMod k)ˣ)
    (hs : s^2 = 1) {u v p d r : ZMod k}
    (hu : u = ↑(s*h*b)) (hp : p = ↑b) (hr : r = ↑j)
    (hd : d = ↑(h^2*b/j)) (level : u*v = p*d*r) : v = ↑(s*h*b) := by
  have units_equal : b*(h^2*b/j)*j = (s*h*b)*(s*h*b) := by
    calc b*(h^2*b/j)*j = b*(h^2*b) := by rw [mul_assoc, div_mul_cancel]
         _ = h^2*b^2 := by simp only [pow_two]; ac_rfl
         _ = s^2*(h^2*b^2) := by rw [hs, one_mul]
         _ = (s*h*b)*(s*h*b) := by simp only [pow_two]; ac_rfl
  subst u p d r
  have eqprod : (↑(s*h*b) : ZMod k)*v = ↑(s*h*b)*↑(s*h*b) :=
    level.trans (congrArg (fun a : (ZMod k)ˣ => (a : ZMod k)) units_equal)
  have canceled := congrArg (fun z : ZMod k => (↑((s*h*b)⁻¹) : ZMod k)*z) eqprod
  simpa only [← mul_assoc, Units.inv_mul, one_mul] using canceled

/-- A fixed positive level cannot have cap distinct prime divisors from a
    band whose smallest possible product of cap factors exceeds that level. -/
theorem large_prime_divisors_bound {n R cap : ℕ} (hn : 0 < n) (hR : 0 < R)
    (S : Finset ℕ) (factors : ∀ r ∈ S, r.Prime ∧ r ∣ n ∧ R ≤ r)
    (size : n < R^cap) : S.card < cap := by
  have included : S ⊆ n.primeFactors := by
    intro r hr
    obtain ⟨prime, dvd, _⟩ := factors r hr
    exact prime.mem_primeFactors dvd hn.ne'
  have divisor : (∏ r ∈ S, r) ∣ n :=
    (Finset.prod_dvd_prod_of_subset S n.primeFactors id included).trans
      (Nat.prod_primeFactors_dvd n)
  have lower : R^S.card ≤ ∏ r ∈ S, r := by
    calc R^S.card = ∏ _r ∈ S, R := by simp
         _ ≤ ∏ r ∈ S, r := Finset.prod_le_prod' (fun r hr => (factors r hr).2.2)
  by_contra! hcard
  exact (not_le_of_gt size) (((Nat.pow_le_pow_right hR hcard).trans lower).trans
    (Nat.le_of_dvd hn divisor))

/-- Passing from certificates to ordered pairs with a bounded number
    of certificates per pair, with no independence assumption. -/
theorem certificate_multiplicity_bound {ι κ : Type*} [DecidableEq κ]
    (S : Finset ι) (pair : ι → κ) (cap : ℕ)
    (bound : ∀ y ∈ S.image pair, (S.filter (fun a => pair a = y)).card ≤ cap) :
    S.card ≤ (S.image pair).card*cap := by
  calc S.card = ∑ y ∈ S.image pair, (S.filter (fun a => pair a = y)).card :=
         Finset.card_eq_sum_card_image pair S
       _ ≤ ∑ _y ∈ S.image pair, cap := Finset.sum_le_sum bound
       _ = _ := by simp

/-- Numeric coefficient after the geometric comparison and the largest
    admitted certificate multiplicity in the main theorem. -/
theorem quantitative_pair_constant {target scale certificates pairs : ℝ}
    (ht : 0 ≤ target) (hs : target/400 ≤ scale)
    (hc : scale/(128*10^6) ≤ certificates) (hm : certificates ≤ 100*pairs) :
    target/(10^20) ≤ pairs := by
  linarith

open Finset

/-- In a finite progression with step coprime to l, each block of length l
    can contain at most one multiple of l. The initial residue is arbitrary. -/
theorem progression_multiples_bound (start step l length : ℕ) (cop : l.Coprime step) :
    ((range length).filter (fun i => l ∣ start + step*i)).card ≤ length/l + 1 := by
  let S := (range length).filter (fun i => l ∣ start + step*i)
  have bound : S.card ≤ (range (length/l + 1)).card := by
    apply card_le_card_of_injOn (fun i => i/l)
    · intro i hi
      have hi' := mem_range.mp (mem_filter.mp hi).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hi'.le))
    · intro i hi j hj blocks
      have di := Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hi).2
      have dj := Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hj).2
      have same : i ≡ j [MOD l] :=
        Nat.ModEq.cancel_left_of_coprime cop ((di.trans dj.symm).add_left_cancel' start)
      change i % l = j % l at same
      change i/l = j/l at blocks
      calc i = i % l + l*(i/l) := (Nat.mod_add_div i l).symm
           _ = j % l + l*(j/l) := by rw [same, blocks]
           _ = j := Nat.mod_add_div j l
  simpa [S] using bound

/-- Each non-coprime pair of positive candidates has a common prime no
    larger than its first component. This is the finite sieve in (14). -/
theorem common_prime_pair_cover (D U : Finset ℕ) (K : ℕ)
    (bounded : ∀ d ∈ D, 0 < d ∧ d ≤ K) :
    ((D ×ˢ U).filter (fun z => ¬z.1.Coprime z.2)).card ≤
      ∑ l ∈ (range (K+1)).filter Nat.Prime,
        (D.filter (fun d => l ∣ d)).card * (U.filter (fun u => l ∣ u)).card := by
  let ps := (range (K+1)).filter Nat.Prime
  let multiples := fun l => (D.filter (fun d => l ∣ d)) ×ˢ (U.filter (fun u => l ∣ u))
  have covered : (D ×ˢ U).filter (fun z => ¬z.1.Coprime z.2) ⊆ ps.biUnion multiples := by
    intro z hz
    obtain ⟨member, not_coprime⟩ := mem_filter.mp hz
    obtain ⟨hd, hu⟩ := mem_product.mp member
    obtain ⟨l, prime, divides⟩ := Nat.exists_prime_and_dvd not_coprime
    have ld := divides.trans (Nat.gcd_dvd_left z.1 z.2)
    have lu := divides.trans (Nat.gcd_dvd_right z.1 z.2)
    have lk := (Nat.le_of_dvd (bounded _ hd).1 ld).trans (bounded _ hd).2
    exact mem_biUnion.mpr ⟨l, mem_filter.mpr ⟨mem_range.mpr (by omega), prime⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨hd, ld⟩, mem_filter.mpr ⟨hu, lu⟩⟩⟩
  calc _ ≤ (ps.biUnion multiples).card := card_le_card covered
       _ ≤ ∑ l ∈ ps, (multiples l).card := card_biUnion_le
       _ = _ := by simp [multiples, ps]

/-- A uniform strict majorant for the main term in the common-prime
    union bound, obtained by telescoping after the term 1/10². -/
theorem reciprocal_square_sieve_constant (terms : ℕ) :
    ∑ i ∈ range terms, 1/((i : ℝ)+2)^2 < 13/20 := by
  have first_nine : ∑ i ∈ range 9, 1/((i : ℝ)+2)^2 < 13/20-1/10 := by
    norm_num [sum_range_succ]
  have tail (n : ℕ) :
      ∑ i ∈ range n, 1/((i : ℝ)+11)^2 ≤ 1/10-1/((n : ℝ)+10) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have step : 1/((n : ℝ)+11)^2 ≤ 1/((n : ℝ)+10)-1/((n : ℝ)+11) := by
        have pos : 0 < (n : ℝ)+10 := by positivity
        have pos' : 0 < (n : ℝ)+11 := by positivity
        field_simp
        nlinarith [sq_nonneg (n : ℝ)]
      rw [sum_range_succ, Nat.cast_succ, show (n : ℝ)+1+10 = n+11 by ring]
      linarith only [ih, step]
  by_cases short : terms ≤ 9
  · have monotone : ∑ i ∈ range terms, 1/((i : ℝ)+2)^2 ≤
          ∑ i ∈ range 9, 1/((i : ℝ)+2)^2 :=
      sum_le_sum_of_subset_of_nonneg (range_mono short) (by intros; positivity)
    linarith
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 9 ≤ terms)
    rw [sum_range_add]
    have shift (i : ℕ) : ((9+i : ℕ) : ℝ)+2 = (i : ℝ)+11 := by push_cast; ring
    simp_rw [shift]
    have positive : 0 ≤ 1/((n : ℝ)+10) := by positivity
    linarith only [first_nine, tail n, positive]

/-- A set of pairs (p,d) may already have been filtered by the discrepancy
    at p. Grouping by p*d preserves every finite weighted sum if p ≥ P and
    the products are positive and below P², as in (13). -/
theorem sum_over_selected_prime_products {α : Type*} [AddCommMonoid α]
    (P : ℕ) (S : Finset (ℕ × ℕ)) (f : ℕ → α)
    (bounds : ∀ t ∈ S, t.1.Prime ∧ P ≤ t.1 ∧ 0 < t.2 ∧ t.1*t.2 < P^2) :
    (∑ m ∈ S.image (fun t => t.1*t.2), f m) = ∑ t ∈ S, f (t.1*t.2) := by
  apply Finset.sum_image
  intro a ha b hb eq
  obtain ⟨pa, Pa, _, _⟩ := bounds a ha
  obtain ⟨pb, Pb, db, mb⟩ := bounds b hb
  have small : b.2 < a.1 := by
    by_contra! bad
    have large : P*P ≤ b.1*b.2 := Nat.mul_le_mul Pb (Pa.trans bad)
    exact mb.not_ge (by simpa only [pow_two] using large)
  obtain ⟨prime_eq, factor_eq⟩ := prime_factorization_unique pa pb db small eq
  exact Prod.ext prime_eq factor_eq

/-- When 0 < μ < 1/2 is the exponent of the level, there is a positive
    factor band within the dispersion range and a uniform multiplicity cap. -/
theorem rational_strip_factor_budget {μ : ℝ} (pos : 0 < μ) (half : μ < 1/2) :
    let ρ : ℝ := min (1/100) (μ/2)
    0 < ρ ∧ ρ ≤ 1/100 ∧ 0 < μ-ρ ∧ μ < 50*ρ := by
  dsimp only
  rcases le_total (1/100 : ℝ) (μ/2) with h | h
  · rw [min_eq_left h]
    exact ⟨by norm_num, le_rfl, by linarith, by linarith⟩
  · rw [min_eq_right h]
    exact ⟨by linarith, h, by linarith, by linarith⟩

/-- In the central square with |x*y| < p-1, only the two diagonal
    units can solve the inverse congruence. -/
theorem inverse_below_one_period {p x y : ℤ} (bound : |x*y| < p-1)
    (inverse : x*y ≡ 1 [ZMOD p]) : x = 1 ∧ y = 1 ∨ x = -1 ∧ y = -1 := by
  have sides := abs_lt.mp bound
  have near : |1-x*y| < p := abs_lt.mpr ⟨by linarith, by linarith⟩
  have zero := Int.eq_zero_of_abs_lt_dvd (Int.modEq_iff_dvd.mp inverse) near
  exact Int.eq_one_or_neg_one_of_mul_eq_one' (by linarith)

/-- One exceptional set serves every cell, including cells with different
    eligible primes. A prime may have its worst discrepancy at its own cell. -/
theorem simultaneous_exceptional_set {ι κ : Type*} [DecidableEq ι]
    (cells : Finset κ) (eligible : κ → Finset ι) (actual expected : κ → ι → ℝ)
    (threshold error : ℝ) (positive : 0 < threshold)
    (main_term : ∀ j ∈ cells, ∀ i ∈ eligible j, 2*threshold ≤ expected j i)
    (dispersion : ∀ j ∈ cells, ∀ F ⊆ eligible j,
      |∑ i ∈ F, (actual j i - expected j i)| ≤ error) :
    ∃ E : Finset ι, (E.card : ℝ)*threshold ≤ (cells.card : ℝ)*error ∧
      ∀ j ∈ cells, ∀ i ∈ eligible j, i ∉ E → threshold ≤ actual j i := by
  classical
  let bad (j : κ) := (eligible j).filter (fun i => actual j i < threshold)
  have per_cell (j : κ) (hj : j ∈ cells) : ((bad j).card : ℝ)*threshold ≤ error := by
    apply exceptional_count_from_signed_error (bad j) (actual j) (expected j)
    · intro i hi
      obtain ⟨included, small⟩ := mem_filter.mp hi
      linarith [main_term j hj i included]
    · exact dispersion j hj (bad j) (filter_subset _ _)
  have union_bound : ((cells.biUnion bad).card : ℝ) ≤
      ∑ j ∈ cells, ((bad j).card : ℝ) := by
    exact_mod_cast (show (cells.biUnion bad).card ≤ ∑ j ∈ cells, (bad j).card
      from card_biUnion_le)
  refine ⟨cells.biUnion bad, ?_, ?_⟩
  · calc
      _ ≤ (∑ j ∈ cells, ((bad j).card : ℝ))*threshold :=
        mul_le_mul_of_nonneg_right union_bound positive.le
      _ = ∑ j ∈ cells, ((bad j).card : ℝ)*threshold := Finset.sum_mul ..
      _ ≤ ∑ _j ∈ cells, error := sum_le_sum per_cell
      _ = _ := by simp [nsmul_eq_mul]
  · intro j hj i hi outside
    by_contra! small
    exact outside (mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hi, small⟩⟩)

end Erdos445Research.RationalTent
