import Mathlib

/-! The two coordinate axes in the Fourier expansion of the inverse graph. -/

namespace Erdos445Research.TentBilinear
open Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

private theorem split_sum (f : K → ℂ) :
    (∑ x, f x) = (∑ x ∈ univ.erase 0, f x) + f 0 :=
  (sum_erase_add univ f (mem_univ 0)).symm

noncomputable def kernel (ψ : AddChar K ℂ) (a b : K) : ℂ :=
  (∑ x : K, ψ (x*a+x⁻¹*b)) - 1

theorem punctured (ψ : AddChar K ℂ) (a b : K) :
    kernel ψ a b = ∑ x ∈ univ.erase 0, ψ (x*a+x⁻¹*b) := by
  unfold kernel
  rw [split_sum]
  simp

private theorem axes (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive) (a : K) :
    kernel ψ a 0 = (if a=0 then (Fintype.card K : ℂ) else 0)-1 ∧
    kernel ψ 0 a = (if a=0 then (Fintype.card K : ℂ) else 0)-1 := by
  have perm : (∑ x : K, ψ (x⁻¹*a)) = ∑ x : K, ψ (x*a) :=
    Fintype.sum_bijective Inv.inv inv_bijective _ (fun x => ψ (x*a)) (fun _ => rfl)
  simp [kernel, perm, AddChar.sum_mulShift _ hψ]

/-- Fourier expansion on the punctured inverse graph, with the axes evaluated. -/
theorem weighted_axes (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (w : K → ℂ) (w0 : w 0=1) :
    (∑ a, ∑ b, w a*w b*kernel ψ a b) =
      (Fintype.card K : ℂ)+1-2*(∑ a, w a)+
        ∑ a ∈ univ.erase 0, ∑ b ∈ univ.erase 0, w a*w b*kernel ψ a b := by
  let A := (univ : Finset K).erase 0
  have inner {a : K} (ha : a∈A) :
      (∑ b, w a*w b*kernel ψ a b) = (∑ b ∈ A, w a*w b*kernel ψ a b)-w a := by
    rw [split_sum]
    simp [A, (axes ψ hψ a).1, (mem_erase.mp ha).1, w0, sub_eq_add_neg]
  have zerorow : (∑ b, w 0*w b*kernel ψ 0 b) =
      -(∑ b ∈ A, w b)+(Fintype.card K : ℂ)-1 := by
    rw [split_sum]
    have hz {b : K} (hb : b∈A) : w 0*w b*kernel ψ 0 b = -w b := by
      simp [w0, (axes ψ hψ b).2, (mem_erase.mp hb).1]
    change (∑ b ∈ A, _) + _ = _
    rw [sum_congr rfl (fun b hb => hz hb), sum_neg_distrib]
    simp [w0, (axes ψ hψ 0).1]
    ring
  calc (∑ a, ∑ b, w a*w b*kernel ψ a b) =
        (∑ a ∈ A, ∑ b, w a*w b*kernel ψ a b) + ∑ b, w 0*w b*kernel ψ 0 b :=
          split_sum _
    _ = _ := by
      rw [sum_congr rfl (fun a ha => inner ha), zerorow, sum_sub_distrib, split_sum w, w0]
      dsimp [A]
      ring

theorem graph_expansion (ψ : AddChar K ℂ) (w : K → ℂ) :
    (∑ x ∈ univ.erase 0,
      (∑ a, w a*ψ (x*a))*(∑ b, w b*ψ (x⁻¹*b))) =
    ∑ a, ∑ b, w a*w b*kernel ψ a b := by
  simp_rw [punctured, sum_mul_sum, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro x _
  rw [ψ.map_add_eq_mul]
  ring

omit [DecidableEq K] in
theorem product_kernel (ψ : AddChar K ℂ) {a : K} (ha : a≠0) (b : K) :
    kernel ψ a b = kernel ψ 1 (a*b) := by
  unfold kernel
  congr 1
  apply Fintype.sum_bijective (fun x : K => x*a) (mulRight_bijective₀ _ ha)
  intro x
  congr 1
  simp only [mul_one, mul_inv_rev]
  congr 1
  calc x⁻¹*b = (a⁻¹*a)*(x⁻¹*b) := by rw [inv_mul_cancel₀ ha, one_mul]
       _ = _ := by ring

/-- Fourier weights with value one at zero give the two explicit axis corrections. -/
theorem inverse_detector (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (w : K → ℂ) (w0 : w 0=1) :
    (∑ x ∈ univ.erase 0, (∑ a, w a*ψ (x*a))*(∑ b, w b*ψ (x⁻¹*b))) =
      (Fintype.card K : ℂ)+1-2*(∑ a, w a)+
      ∑ a ∈ univ.erase 0, ∑ b ∈ univ.erase 0, w a*w b*kernel ψ 1 (a*b) := by
  rw [graph_expansion, weighted_axes ψ hψ w w0]
  congr 1
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b _
  rw [product_kernel ψ (mem_erase.mp ha).1 b]

/-- The two divisor representations carry this phase difference even with
    distinct rough cofactors s and t and independent signs A and B. -/
theorem factorisation_phase (A B s t g h u v : ℤ) :
    (A*s*(g*u)+B*t*(h*v))-(A*s*(g*v)+B*t*(h*u)) =
      (u-v)*(A*s*g-B*t*h) := by ring

/-- Sum of the phases of divisor representations of a fixed integer product. -/
noncomputable def productFiber (A B : Finset ℕ) (g : ℕ) (w : ℕ → ℕ → ℂ) : ℂ :=
  ∑ a ∈ A, ∑ b ∈ B, if a*b=g then w a b else 0

/-- A restriction such as smoothness, which holds for a product exactly when
    it holds for both factors, removes whole fibers with their phases intact. -/
theorem productFiber_mask (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ a b, P (a*b) ↔ P a ∧ P b)
    (A B : Finset ℕ) (g : ℕ) (w : ℕ → ℕ → ℂ) :
    productFiber A B g (fun a b => if P a ∧ P b then w a b else 0) =
    if P g then productFiber A B g w else 0 := by
  by_cases hg : P g
  · rw [if_pos hg]
    unfold productFiber
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    by_cases h : a*b=g
    · have hab : P a ∧ P b := (hP a b).mp (h ▸ hg)
      simp [h, hab]
    · simp [h]
  · rw [if_neg hg]
    unfold productFiber
    apply sum_eq_zero
    intro a _
    apply sum_eq_zero
    intro b _
    by_cases h : a*b=g
    · have hab : ¬(P a ∧ P b) := fun hp => hg (h ▸ (hP a b).mpr hp)
      simp [h, hab]
    · simp [h]

/-- The masked sum of absolute values is controlled by the unmasked
    product-fiber energy on any finite set containing the products of interest. -/
theorem productFiber_energy (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ a b, P (a*b) ↔ P a ∧ P b)
    (A B G : Finset ℕ) (w : ℕ → ℕ → ℂ) :
    (∑ g ∈ G, ‖productFiber A B g (fun a b => if P a ∧ P b then w a b else 0)‖)^2 ≤
    (G.card : ℝ) * ∑ g ∈ G, ‖productFiber A B g w‖^2 := by
  calc
    _ ≤ (G.card : ℝ) * ∑ g ∈ G,
          ‖productFiber A B g (fun a b => if P a ∧ P b then w a b else 0)‖^2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro g _
      rw [productFiber_mask P hP]
      by_cases hg : P g
      · simp [hg]
      · simp [hg]

/-- At the endpoint the natural bilinear scale exceeds the detection scale
    by the square of the extra factor in the frequency length. -/
theorem critical_scale (p t : ℝ) (hp : 0 ≤ p) :
    (Real.sqrt (Real.sqrt p) * t)^2 * Real.sqrt p = p*t^2 := by
  rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  calc Real.sqrt p*t^2*Real.sqrt p = (Real.sqrt p)^2*t^2 := by ring
       _ = p*t^2 := by rw [Real.sq_sqrt hp]

end Erdos445Research.TentBilinear
