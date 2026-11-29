import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2
import Mathlib

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H1: hypothesis H1 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2
-- Credit: @Deathtr0yer

/-!
# Invariance of WeierstrassCurve.LFunction under admissible VariableChange ℚ

Proves (C • E).LFunction = E.LFunction for every elliptic curve E over ℚ and every
admissible C : WeierstrassCurve.VariableChange ℚ.

At every finite place p : HeightOneSpectrum (𝓞 ℚ), (C • E).baseChange (p.adicCompletion ℚ) and
E.baseChange (p.adicCompletion ℚ) differ by an admissible variable change, so their chosen
minimal models over p.adicCompletionIntegers ℚ differ by an admissible variable change Cdiff
between two minimal models. By Silverman Prop. VII.1.3(b) (valid in all characteristics including
char 2 and 3), Cdiff is integral with unit u, hence induces a variable change on the reduced
curve over the residue field, preserving reduction type, split-multiplicative quadratic splitting,
and affine point counts. Thus the local polynomials and local Euler factors agree at every prime.
-/

namespace BSDVarChangeLFunction

open WeierstrassCurve NumberField IsDedekindDomain
open scoped WithZero
/- ### Part 2: Silverman Prop. VII.1.3(b) over any ValuationRing -/

lemma variableChange_integral_of_unit_u {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [IsIntegral R W]
    (C : WeierstrassCurve.VariableChange K) [IsIntegral R (C • W)]
    (hu : ValuationRing.valuation R K C.u = 1) :
    ValuationRing.valuation R K C.r ≤ 1 ∧
      ValuationRing.valuation R K C.s ≤ 1 ∧
      ValuationRing.valuation R K C.t ≤ 1 := by
  let v := ValuationRing.valuation R K
  have hv_int : ∀ x : R, v (algebraMap R K x) ≤ 1 := fun x ↦
    (ValuationRing.mem_integer_iff R K (algebraMap R K x)).mpr ⟨x, rfl⟩
  have hWa1 : v W.a₁ ≤ 1 := by rw [← integralModel_a₁_eq R W]; exact hv_int _
  have hWa2 : v W.a₂ ≤ 1 := by rw [← integralModel_a₂_eq R W]; exact hv_int _
  have hWa3 : v W.a₃ ≤ 1 := by rw [← integralModel_a₃_eq R W]; exact hv_int _
  have hWa4 : v W.a₄ ≤ 1 := by rw [← integralModel_a₄_eq R W]; exact hv_int _
  have hWa6 : v W.a₆ ≤ 1 := by rw [← integralModel_a₆_eq R W]; exact hv_int _
  have hCa1 : v (C • W).a₁ ≤ 1 := by rw [← integralModel_a₁_eq R (C • W)]; exact hv_int _
  have hCa2 : v (C • W).a₂ ≤ 1 := by rw [← integralModel_a₂_eq R (C • W)]; exact hv_int _
  have hCa3 : v (C • W).a₃ ≤ 1 := by rw [← integralModel_a₃_eq R (C • W)]; exact hv_int _
  have hCa4 : v (C • W).a₄ ≤ 1 := by rw [← integralModel_a₄_eq R (C • W)]; exact hv_int _
  have hCa6 : v (C • W).a₆ ≤ 1 := by rw [← integralModel_a₆_eq R (C • W)]; exact hv_int _
  have hu' : v (C.u : K) = 1 := hu
  have hu0 : (C.u : K) ≠ 0 := C.u.ne_zero
  have ha1_eq : 2 * C.s = (C.u : K) * (C • W).a₁ - W.a₁ := by
    have h := W.variableChange_a₁ C
    rw [Units.val_inv_eq_inv_val] at h
    rw [h]; field_simp [hu0]; ring
  have hv2s : v (2 * C.s) ≤ 1 := by
    rw [ha1_eq]
    refine (v.map_sub _ _).trans (max_le ?_ hWa1)
    rw [map_mul, hu', one_mul]
    exact hCa1
  have ha2_eq : C.s ^ 2 = W.a₂ - C.s * W.a₁ + 3 * C.r - (C.u : K) ^ 2 * (C • W).a₂ := by
    have h := W.variableChange_a₂ C
    rw [Units.val_inv_eq_inv_val] at h
    rw [h]; field_simp [hu0]; ring
  have ha3_eq : 2 * C.t = (C.u : K) ^ 3 * (C • W).a₃ - W.a₃ - C.r * W.a₁ := by
    have h := W.variableChange_a₃ C
    rw [Units.val_inv_eq_inv_val] at h
    rw [h]; field_simp [hu0]; ring
  have ha4_eq : 3 * C.r ^ 2 = (C.u : K) ^ 4 * (C • W).a₄ - W.a₄ + C.s * W.a₃ -
      2 * C.r * W.a₂ + C.t * W.a₁ + C.r * C.s * W.a₁ + 2 * C.s * C.t := by
    have h := W.variableChange_a₄ C
    rw [Units.val_inv_eq_inv_val] at h
    rw [h]; field_simp [hu0]; ring
  have ha6_eq : C.r ^ 3 - C.t ^ 2 = (C.u : K) ^ 6 * (C • W).a₆ - W.a₆ - C.r * W.a₄ -
      C.r ^ 2 * W.a₂ + C.t * W.a₃ + C.r * C.t * W.a₁ := by
    have h := W.variableChange_a₆ C
    rw [Units.val_inv_eq_inv_val] at h
    rw [h]; field_simp [hu0]; ring
  have hv_nat : ∀ n : ℕ, v (n : K) ≤ 1 := fun n ↦ by
    have h : (n : K) = algebraMap R K (n : R) := by simp
    rw [h]; exact hv_int _
  have hv_u_pow : ∀ k : ℕ, v ((C.u : K) ^ k) = 1 := fun k ↦ by rw [map_pow, hu', one_pow]
  -- Step 1: v C.r ≤ 1.
  have hvr_le : v C.r ≤ 1 := by
    by_contra hr_gt
    push Not at hr_gt
    have hr_pos : 0 < v C.r := zero_le.trans_lt hr_gt
    have hr2 : v C.r < v (C.r ^ 2) := by
      rw [map_pow, sq]; exact lt_mul_of_one_lt_right hr_pos hr_gt
    have hr2_pos : 0 < v (C.r ^ 2) := hr_pos.trans hr2
    have hr3 : v (C.r ^ 2) < v (C.r ^ 3) := by
      rw [map_pow, map_pow, pow_succ]; exact lt_mul_of_one_lt_right (pow_pos hr_pos 2) hr_gt
    have hr3_gt1 : 1 < v (C.r ^ 3) := hr_gt.trans (hr2.trans hr3)
    have hrt_eq : v (C.r ^ 3) = v (C.t ^ 2) := by
      rcases lt_trichotomy (v (C.r ^ 3)) (v (C.t ^ 2)) with hlt | heq | hgt
      · exfalso
        have h_lhs : v (C.r ^ 3 - C.t ^ 2) = v (C.t ^ 2) := v.map_sub_eq_of_lt_right hlt
        have ht_gt1 : 1 < v C.t := by
          by_contra ht_le; push Not at ht_le
          have : v (C.t ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one' ht_le 2
          exact (hr3_gt1.trans hlt).not_ge this
        have ht_pos : 0 < v C.t := zero_le.trans_lt ht_gt1
        have hrt_lt : v C.r * v C.t < v (C.t ^ 2) := by
          by_contra hge; push Not at hge
          have h1 : v (C.t ^ 2) ^ 3 ≤ (v C.r * v C.t) ^ 3 := pow_le_pow_left' hge 3
          have h2 : (v C.r * v C.t) ^ 3 = v (C.r ^ 3) * (v C.t) ^ 3 := by
            rw [mul_pow, map_pow]
          have h3 : v (C.t ^ 2) ^ 3 = v (C.t ^ 2) * (v C.t) ^ 4 := by
            rw [map_pow, ← pow_mul, ← pow_add]
          have ht3_pos : 0 < (v C.t) ^ 3 := pow_pos ht_pos 3
          have h4 : (v C.t) ^ 3 < (v C.t) ^ 4 := by
            rw [pow_succ]; exact lt_mul_of_one_lt_right ht3_pos ht_gt1
          have h5a : v (C.r ^ 3) * (v C.t) ^ 3 < v (C.t ^ 2) * (v C.t) ^ 3 :=
            (mul_lt_mul_iff_left₀ ht3_pos).mpr hlt
          have h5b : v (C.t ^ 2) * (v C.t) ^ 3 < v (C.t ^ 2) * (v C.t) ^ 4 :=
            (mul_lt_mul_iff_right₀ (zero_le.trans_lt (hr3_gt1.trans hlt))).mpr h4
          rw [h2, h3] at h1
          exact (h5a.trans h5b).not_ge h1
        have h_rhs : v ((C.u : K) ^ 6 * (C • W).a₆ - W.a₆ - C.r * W.a₄ -
            C.r ^ 2 * W.a₂ + C.t * W.a₃ + C.r * C.t * W.a₁) < v (C.t ^ 2) := by
          refine v.map_add_lt ?_ ?_
          · refine v.map_add_lt ?_ ?_
            · refine v.map_sub_lt ?_ ?_
              · refine v.map_sub_lt ?_ ?_
                · refine v.map_sub_lt ?_ ?_
                  · rw [map_mul, hv_u_pow, one_mul]; exact hCa6.trans_lt (hr3_gt1.trans hlt)
                  · exact hWa6.trans_lt (hr3_gt1.trans hlt)
                · rw [map_mul]; exact (mul_le_of_le_one_right zero_le hWa4).trans_lt
                    ((hr2.trans hr3).trans hlt)
              · rw [map_mul]; exact (mul_le_of_le_one_right zero_le hWa2).trans_lt (hr3.trans hlt)
            · rw [map_mul]; refine (mul_le_of_le_one_right zero_le hWa3).trans_lt ?_
              rw [map_pow, sq]; exact lt_mul_of_one_lt_right ht_pos ht_gt1
          · rw [map_mul, map_mul]; exact (mul_le_of_le_one_right zero_le hWa1).trans_lt hrt_lt
        rw [ha6_eq] at h_lhs
        exact h_rhs.ne h_lhs
      · exact heq
      · exfalso
        have h_lhs : v (C.r ^ 3 - C.t ^ 2) = v (C.r ^ 3) := v.map_sub_eq_of_lt_left hgt
        have hrt_lt : v C.r * v C.t < v (C.r ^ 3) := by
          by_contra hge; push Not at hge
          have h1 : v (C.r ^ 3) ^ 2 ≤ (v C.r * v C.t) ^ 2 := pow_le_pow_left' hge 2
          have h2 : (v C.r * v C.t) ^ 2 = (v C.r) ^ 2 * v (C.t ^ 2) := by
            rw [mul_pow, map_pow]
          have h3 : v (C.r ^ 3) ^ 2 = (v C.r) ^ 3 * v (C.r ^ 3) := by
            rw [map_pow, ← pow_mul, ← pow_add]
          have h4 : (v C.r) ^ 2 < (v C.r) ^ 3 := by
            rw [← map_pow, ← map_pow]; exact hr3
          have h5a : (v C.r) ^ 2 * v (C.t ^ 2) < (v C.r) ^ 2 * v (C.r ^ 3) :=
            (mul_lt_mul_iff_right₀ (pow_pos hr_pos 2)).mpr hgt
          have h5b : (v C.r) ^ 2 * v (C.r ^ 3) < (v C.r) ^ 3 * v (C.r ^ 3) :=
            (mul_lt_mul_iff_left₀ (zero_le.trans_lt hr3_gt1)).mpr h4
          rw [h2, h3] at h1
          exact (h5a.trans h5b).not_ge h1
        have ht_lt : v C.t < v (C.r ^ 3) := by
          by_cases ht1 : v C.t ≤ 1
          · exact ht1.trans_lt hr3_gt1
          · push Not at ht1
            have : v C.t < v (C.t ^ 2) := by
              rw [map_pow, sq]; exact lt_mul_of_one_lt_right (zero_le.trans_lt ht1) ht1
            exact this.trans hgt
        have h_rhs : v ((C.u : K) ^ 6 * (C • W).a₆ - W.a₆ - C.r * W.a₄ -
            C.r ^ 2 * W.a₂ + C.t * W.a₃ + C.r * C.t * W.a₁) < v (C.r ^ 3) := by
          refine v.map_add_lt ?_ ?_
          · refine v.map_add_lt ?_ ?_
            · refine v.map_sub_lt ?_ ?_
              · refine v.map_sub_lt ?_ ?_
                · refine v.map_sub_lt ?_ ?_
                  · rw [map_mul, hv_u_pow, one_mul]; exact hCa6.trans_lt hr3_gt1
                  · exact hWa6.trans_lt hr3_gt1
                · rw [map_mul]; exact (mul_le_of_le_one_right zero_le hWa4).trans_lt (hr2.trans hr3)
              · rw [map_mul]; exact (mul_le_of_le_one_right zero_le hWa2).trans_lt hr3
            · rw [map_mul]; exact (mul_le_of_le_one_right zero_le hWa3).trans_lt ht_lt
          · rw [map_mul, map_mul]; exact (mul_le_of_le_one_right zero_le hWa1).trans_lt hrt_lt
        rw [ha6_eq] at h_lhs
        exact h_rhs.ne h_lhs
    -- Split on whether v 2 = 1 or v 2 < 1.
    have hv2_le : v (2 : K) ≤ 1 := hv_nat 2
    rcases hv2_le.eq_or_lt with hv2_eq | hv2_lt
    · -- Residue char != 2: a3 gives v t <= v r, contradicting v (r^3) = v (t^2).
      have hvt_le : v C.t ≤ v C.r := by
        have h2t : v (2 * C.t) ≤ v C.r := by
          rw [ha3_eq]
          refine (v.map_sub _ _).trans (max_le ?_ ?_)
          · refine (v.map_sub _ _).trans (max_le ?_ (hWa3.trans hr_gt.le))
            rw [map_mul, hv_u_pow, one_mul]; exact hCa3.trans hr_gt.le
          · rw [map_mul]; exact mul_le_of_le_one_right zero_le hWa1
        rwa [map_mul, hv2_eq, one_mul] at h2t
      have h1 : v (C.t ^ 2) ≤ v (C.r ^ 2) := by
        rw [map_pow, map_pow]; exact pow_le_pow_left' hvt_le 2
      exact (h1.trans_lt hr3).ne hrt_eq.symm
    · -- Residue char = 2: v 3 = 1, v s < v r, v t < v (r^2), contradicting a4.
      have hv3_eq : v (3 : K) = 1 := by
        have h3 : (3 : K) = 2 + 1 := by norm_num
        rw [h3, v.map_add_eq_of_lt_right (by simpa using hv2_lt), map_one]
      have hvs_lt : v C.s < v C.r := by
        by_contra hs_ge; push Not at hs_ge
        have hs_gt1 : 1 < v C.s := hr_gt.trans_le hs_ge
        have hs2 : v C.s < v (C.s ^ 2) := by
          rw [map_pow, sq]; exact lt_mul_of_one_lt_right (zero_le.trans_lt hs_gt1) hs_gt1
        have h_rhs : v (W.a₂ - C.s * W.a₁ + 3 * C.r - (C.u : K) ^ 2 * (C • W).a₂) < v (C.s ^ 2) := by
          refine v.map_sub_lt ?_ ?_
          · refine v.map_add_lt ?_ ?_
            · refine v.map_sub_lt (hWa2.trans_lt (hs_gt1.trans hs2)) ?_
              rw [map_mul]; exact (mul_le_of_le_one_right zero_le hWa1).trans_lt hs2
            · rw [map_mul, hv3_eq, one_mul]; exact hs_ge.trans_lt hs2
          · rw [map_mul, hv_u_pow, one_mul]; exact hCa2.trans_lt (hs_gt1.trans hs2)
        rw [← ha2_eq] at h_rhs
        exact h_rhs.ne rfl
      have hvt_lt_r2 : v C.t < v (C.r ^ 2) := by
        by_contra hge; push Not at hge
        have h1 : v (C.r ^ 2) ^ 2 ≤ v C.t ^ 2 := pow_le_pow_left' hge 2
        have h2 : v (C.r ^ 2) ^ 2 = v (C.r ^ 3) * v C.r := by
          rw [map_pow, map_pow, ← pow_mul, ← pow_succ]
        have h3 : v (C.r ^ 3) < v (C.r ^ 3) * v C.r :=
          lt_mul_of_one_lt_right (zero_le.trans_lt hr3_gt1) hr_gt
        rw [h2, ← map_pow] at h1
        exact (h3.trans_le h1).ne hrt_eq
      have h_lhs : v (3 * C.r ^ 2) = v (C.r ^ 2) := by rw [map_mul, hv3_eq, one_mul]
      have h_rhs : v ((C.u : K) ^ 4 * (C • W).a₄ - W.a₄ + C.s * W.a₃ -
          2 * C.r * W.a₂ + C.t * W.a₁ + C.r * C.s * W.a₁ + 2 * C.s * C.t) < v (C.r ^ 2) := by
        refine v.map_add_lt ?_ ?_
        · refine v.map_add_lt ?_ ?_
          · refine v.map_add_lt ?_ ?_
            · refine v.map_sub_lt ?_ ?_
              · refine v.map_add_lt ?_ ?_
                · refine v.map_sub_lt ?_ ?_
                  · rw [map_mul, hv_u_pow, one_mul]; exact hCa4.trans_lt (hr_gt.trans hr2)
                  · exact hWa4.trans_lt (hr_gt.trans hr2)
                · rw [map_mul]; exact (mul_le_of_le_one_right zero_le hWa3).trans_lt (hvs_lt.trans hr2)
              · rw [map_mul, map_mul]
                exact (mul_le_of_le_one_right zero_le hWa2).trans_lt
                  ((mul_le_of_le_one_left zero_le hv2_le).trans_lt hr2)
            · rw [map_mul]; exact (mul_le_of_le_one_right zero_le hWa1).trans_lt hvt_lt_r2
          · rw [map_mul, map_mul]
            refine (mul_le_of_le_one_right zero_le hWa1).trans_lt ?_
            rw [map_pow, sq]
            exact (mul_lt_mul_iff_right₀ hr_pos).mpr hvs_lt
        · rw [map_mul]
          exact (mul_le_of_le_one_left zero_le hv2s).trans_lt hvt_lt_r2
      rw [← ha4_eq, h_lhs] at h_rhs
      exact h_rhs.ne rfl
  -- Step 2: v C.s ≤ 1 from a2.
  have hvs_le : v C.s ≤ 1 := by
    by_contra hs_gt; push Not at hs_gt
    have hs2 : v C.s < v (C.s ^ 2) := by
      rw [map_pow, sq]; exact lt_mul_of_one_lt_right (zero_le.trans_lt hs_gt) hs_gt
    have h_rhs : v (W.a₂ - C.s * W.a₁ + 3 * C.r - (C.u : K) ^ 2 * (C • W).a₂) < v (C.s ^ 2) := by
      refine v.map_sub_lt ?_ ?_
      · refine v.map_add_lt ?_ ?_
        · refine v.map_sub_lt (hWa2.trans_lt (hs_gt.trans hs2)) ?_
          rw [map_mul]; exact (mul_le_of_le_one_right zero_le hWa1).trans_lt hs2
        · rw [map_mul]; exact (mul_le_one' (hv_nat 3) hvr_le).trans_lt (hs_gt.trans hs2)
      · rw [map_mul, hv_u_pow, one_mul]; exact hCa2.trans_lt (hs_gt.trans hs2)
    rw [← ha2_eq] at h_rhs
    exact h_rhs.ne rfl
  -- Step 3: v C.t ≤ 1 from a6.
  have hvt_le : v C.t ≤ 1 := by
    by_contra ht_gt; push Not at ht_gt
    have ht2 : v C.t < v (C.t ^ 2) := by
      rw [map_pow, sq]; exact lt_mul_of_one_lt_right (zero_le.trans_lt ht_gt) ht_gt
    have ht2_eq : C.t ^ 2 = W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
        C.r * C.t * W.a₁ - (C.u : K) ^ 6 * (C • W).a₆ := by
      linear_combination -ha6_eq
    have h_rhs : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
        C.r * C.t * W.a₁ - (C.u : K) ^ 6 * (C • W).a₆) < v (C.t ^ 2) := by
      refine v.map_sub_lt ?_ ?_
      · refine v.map_sub_lt ?_ ?_
        · refine v.map_sub_lt ?_ ?_
          · refine v.map_add_lt ?_ ?_
            · refine v.map_add_lt ?_ ?_
              · refine v.map_add_lt (hWa6.trans_lt (ht_gt.trans ht2)) ?_
                rw [map_mul]; exact (mul_le_one' hvr_le hWa4).trans_lt (ht_gt.trans ht2)
              · rw [map_mul, map_pow]; exact (mul_le_one' (pow_le_one' hvr_le 2) hWa2).trans_lt (ht_gt.trans ht2)
            · rw [map_pow]; exact (pow_le_one' hvr_le 3).trans_lt (ht_gt.trans ht2)
          · rw [map_mul]; exact (mul_le_of_le_one_right zero_le hWa3).trans_lt ht2
        · rw [map_mul, map_mul]
          exact (mul_le_of_le_one_right zero_le hWa1).trans_lt
            ((mul_le_of_le_one_left zero_le hvr_le).trans_lt ht2)
      · rw [map_mul, hv_u_pow, one_mul]; exact hCa6.trans_lt (ht_gt.trans ht2)
    rw [← ht2_eq] at h_rhs
    exact h_rhs.ne rfl
  exact ⟨hvr_le, hvs_le, hvt_le⟩

/- ### Part 3: Local polynomial invariance under minimal-model variable change and DVR isomorphisms -/

lemma split_poly_variableChange {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : WeierstrassCurve.VariableChange F) :
    Polynomial.C (C • W).c₄ * Polynomial.X ^ 2 +
      Polynomial.C ((C • W).a₁ * (C • W).c₄) * Polynomial.X -
      Polynomial.C (54 * (C • W).b₆ - 3 * (C • W).b₂ * (C • W).b₄ + (C • W).a₂ * (C • W).c₄) =
    Polynomial.C ((C.u⁻¹ : F) ^ 6) *
      (Polynomial.C W.c₄ * Polynomial.X ^ 2 + Polynomial.C (W.a₁ * W.c₄) * Polynomial.X -
        Polynomial.C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)).comp
        (Polynomial.C (C.u : F) * Polynomial.X + Polynomial.C C.s) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_comp, Polynomial.pow_comp]
  have h0 : 54 * (C • W).b₆ - 3 * (C • W).b₂ * (C • W).b₄ + (C • W).a₂ * (C • W).c₄ =
      (C.u⁻¹ : F) ^ 6 * (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄ -
        W.a₁ * W.c₄ * C.s - W.c₄ * C.s ^ 2) := by
    rw [WeierstrassCurve.variableChange_a₂, WeierstrassCurve.variableChange_b₂,
      WeierstrassCurve.variableChange_b₄, WeierstrassCurve.variableChange_b₆,
      WeierstrassCurve.variableChange_c₄]
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      Units.val_inv_eq_inv_val]
    field_simp [hu]; ring
  have h1 : (C • W).a₁ * (C • W).c₄ =
      (C.u⁻¹ : F) ^ 6 * (2 * W.c₄ * (C.u : F) * C.s + W.a₁ * W.c₄ * (C.u : F)) := by
    simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_c₄,
      Units.val_inv_eq_inv_val]
    field_simp [hu]; ring
  have h2 : (C • W).c₄ = (C.u⁻¹ : F) ^ 6 * (W.c₄ * (C.u : F) ^ 2) := by
    simp only [WeierstrassCurve.variableChange_c₄, Units.val_inv_eq_inv_val]
    field_simp [hu]
  rw [h0, h1, h2]
  simp only [Polynomial.C_mul, Polynomial.C_add, Polynomial.C_sub, Polynomial.C_pow,
    Polynomial.C_ofNat]
  ring

lemma splits_variableChange_iff {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : WeierstrassCurve.VariableChange F) :
    (Polynomial.C (C • W).c₄ * Polynomial.X ^ 2 +
      Polynomial.C ((C • W).a₁ * (C • W).c₄) * Polynomial.X -
      Polynomial.C (54 * (C • W).b₆ - 3 * (C • W).b₂ * (C • W).b₄ + (C • W).a₂ * (C • W).c₄)).Splits ↔
    (Polynomial.C W.c₄ * Polynomial.X ^ 2 + Polynomial.C (W.a₁ * W.c₄) * Polynomial.X -
      Polynomial.C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)).Splits := by
  have fwd : ∀ (W₀ : WeierstrassCurve F) (C₀ : WeierstrassCurve.VariableChange F),
      (Polynomial.C W₀.c₄ * Polynomial.X ^ 2 + Polynomial.C (W₀.a₁ * W₀.c₄) * Polynomial.X -
        Polynomial.C (54 * W₀.b₆ - 3 * W₀.b₂ * W₀.b₄ + W₀.a₂ * W₀.c₄)).Splits →
      (Polynomial.C (C₀ • W₀).c₄ * Polynomial.X ^ 2 +
        Polynomial.C ((C₀ • W₀).a₁ * (C₀ • W₀).c₄) * Polynomial.X -
        Polynomial.C (54 * (C₀ • W₀).b₆ - 3 * (C₀ • W₀).b₂ * (C₀ • W₀).b₄ + (C₀ • W₀).a₂ * (C₀ • W₀).c₄)).Splits := by
    intro W₀ C₀ hS
    rw [split_poly_variableChange W₀ C₀]
    refine (hS.comp_of_natDegree_le_one ?_).C_mul _
    compute_degree!
  refine ⟨fun h ↦ ?_, fwd W C⟩
  simpa using fwd (C • W) C⁻¹ h

lemma card_affinePoint_variableChange {F : Type*} [Field F] (W : WeierstrassCurve F)
    [hW : W.IsElliptic] (C : WeierstrassCurve.VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  have hEllC : (C • W).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.variableChange_Δ]
    exact (C.u⁻¹.isUnit.pow 12).mul (W.isElliptic_iff.mp hW)
  have hEq_iff : ∀ (W₀ : WeierstrassCurve F) (C₀ : WeierstrassCurve.VariableChange F) (x y : F),
      W₀.toAffine.Equation x y →
      (C₀ • W₀).toAffine.Equation ((C₀.u⁻¹ : F) ^ 2 * (x - C₀.r))
        ((C₀.u⁻¹ : F) ^ 3 * (y - C₀.s * (x - C₀.r) - C₀.t)) := by
    intro W₀ C₀ x y hxy
    rw [WeierstrassCurve.Affine.equation_iff'] at hxy ⊢
    simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆, Units.val_inv_eq_inv_val]
    have hu0 : (C₀.u : F) ≠ 0 := C₀.u.ne_zero
    field_simp [hu0]
    linear_combination hxy
  have hNs : ∀ (W₀ : WeierstrassCurve F) [W₀.IsElliptic] (C₀ : WeierstrassCurve.VariableChange F)
      [(C₀ • W₀).IsElliptic] (x y : F),
      W₀.toAffine.Nonsingular x y →
      (C₀ • W₀).toAffine.Nonsingular ((C₀.u⁻¹ : F) ^ 2 * (x - C₀.r))
        ((C₀.u⁻¹ : F) ^ 3 * (y - C₀.s * (x - C₀.r) - C₀.t)) := by
    intro W₀ _ C₀ _ x y hxy
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular] at hxy ⊢
    exact hEq_iff W₀ C₀ x y hxy
  have hu0 : (C.u : F) ≠ 0 := C.u.ne_zero
  refine Nat.card_congr
    { toFun := fun P ↦ match P with
        | .zero => .zero
        | .some x y h => .some ((C.u : F) ^ 2 * x + C.r)
            ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) (by
              have h1 := hNs (C • W) C⁻¹ x y h
              have hc : C⁻¹ • (C • W) = W := inv_smul_smul C W
              have hx : (((C⁻¹).u⁻¹ : F) ^ 2 * (x - (C⁻¹).r)) = (C.u : F) ^ 2 * x + C.r := by
                rw [WeierstrassCurve.VariableChange.inv_def]
                simp only [inv_inv, Units.val_inv_eq_inv_val]
                field_simp [hu0]; ring
              have hy : (((C⁻¹).u⁻¹ : F) ^ 3 * (y - (C⁻¹).s * (x - (C⁻¹).r) - (C⁻¹).t)) =
                  (C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t := by
                rw [WeierstrassCurve.VariableChange.inv_def]
                simp only [inv_inv, Units.val_inv_eq_inv_val]
                field_simp [hu0]; ring
              rw [hc, hx, hy] at h1
              exact h1)
      invFun := fun P ↦ match P with
        | .zero => .zero
        | .some x y h => .some ((C.u⁻¹ : F) ^ 2 * (x - C.r))
            ((C.u⁻¹ : F) ^ 3 * (y - C.s * (x - C.r) - C.t)) (hNs W C x y h)
      left_inv := fun P ↦ by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.some.injEq]
          constructor <;> (field_simp [hu0]; ring)
      right_inv := fun P ↦ by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.some.injEq]
          constructor <;> (field_simp [hu0]; ring) }

lemma dvr_prime_eq_maximalIdeal {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (I : Ideal R) (hpr : I.IsPrime) (hne : I ≠ ⊥) :
    I = (IsDiscreteValuationRing.maximalIdeal R).asIdeal :=
  IsLocalRing.eq_maximalIdeal (hpr.isMaximal hne)

open scoped Classical in
lemma localPolynomial_eq_of_isMinimal_variableChange {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W₁ : WeierstrassCurve K) [h1 : IsMinimal R W₁] [hEll : W₁.IsElliptic]
    (C : WeierstrassCurve.VariableChange K) [h2 : IsMinimal R (C • W₁)] :
    (letI q : ℤ := Nat.card (IsLocalRing.ResidueField R)
     letI a : ℤ := q + 1 - (Nat.card (W₁.reduction R).toAffine.Point)
     if W₁.HasGoodReduction R then 1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2
     else if W₁.HasSplitMultiplicativeReduction R then 1 - Polynomial.X
     else if W₁.HasMultiplicativeReduction R then 1 + Polynomial.X
     else 1) =
    (letI q : ℤ := Nat.card (IsLocalRing.ResidueField R)
     letI a : ℤ := q + 1 - (Nat.card ((C • W₁).reduction R).toAffine.Point)
     if (C • W₁).HasGoodReduction R then 1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2
     else if (C • W₁).HasSplitMultiplicativeReduction R then 1 - Polynomial.X
     else if (C • W₁).HasMultiplicativeReduction R then 1 + Polynomial.X
     else 1) := by
  have hΔ_le1 : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (C • W₁).Δ ≤
      IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) W₁.Δ := by
    by_contra hlt; push Not at hlt
    have hm := h1.val_Δ_maximal.2 (show IsIntegral R (C • W₁) from inferInstance)
    have haux : WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • W₁) ≤
        WeierstrassCurve.valuation_Δ_aux R (C • W₁) := by
      rw [one_smul]; change (WeierstrassCurve.valuation_Δ_aux R W₁).1 ≤
        (WeierstrassCurve.valuation_Δ_aux R (C • W₁)).1
      rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral,
        WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral]
      exact hlt.le
    have hge := hm haux
    dsimp only at hge
    rw [one_smul] at hge
    have hge' : (WeierstrassCurve.valuation_Δ_aux R (C • W₁)).1 ≤
        (WeierstrassCurve.valuation_Δ_aux R W₁).1 := hge
    rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral,
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral] at hge'
    exact hlt.not_ge hge'
  have hΔ_le2 : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) W₁.Δ ≤
      IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (C • W₁).Δ := by
    by_contra hlt; push Not at hlt
    have hIntInv : IsIntegral R (C⁻¹ • (C • W₁)) := by rw [inv_smul_smul]; exact inferInstance
    have hm := h2.val_Δ_maximal.2 hIntInv
    have haux : WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • (C • W₁)) ≤
        WeierstrassCurve.valuation_Δ_aux R (C⁻¹ • (C • W₁)) := by
      rw [one_smul, inv_smul_smul]
      change (WeierstrassCurve.valuation_Δ_aux R (C • W₁)).1 ≤
        (WeierstrassCurve.valuation_Δ_aux R W₁).1
      rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral,
        WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral]
      exact hlt.le
    have hge := hm haux
    dsimp only at hge
    rw [one_smul, inv_smul_smul] at hge
    have hge' : (WeierstrassCurve.valuation_Δ_aux R W₁).1 ≤
        (WeierstrassCurve.valuation_Δ_aux R (C • W₁)).1 := hge
    rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral,
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral] at hge'
    exact hlt.not_ge hge'
  have hΔ_eq : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (C • W₁).Δ =
      IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) W₁.Δ := le_antisymm hΔ_le1 hΔ_le2
  have hΔne : W₁.Δ ≠ 0 := (W₁.isElliptic_iff.mp hEll).ne_zero
  have huinv_dvr : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (C.u⁻¹ : Kˣ) = 1 := by
    have h1' := hΔ_eq
    rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow] at h1'
    have hΔv0 : IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) W₁.Δ ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr hΔne
    have hpow : (IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) (C.u⁻¹ : Kˣ)) ^ 12 = 1 :=
      mul_right_cancel₀ hΔv0 (by simpa using h1')
    rcases lt_trichotomy (IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) (C.u⁻¹ : Kˣ)) 1 with hlt | heq | hgt
    · exact absurd hpow (pow_lt_one₀ zero_le hlt (by norm_num)).ne
    · exact heq
    · exact absurd hpow (one_lt_pow₀ hgt (by norm_num)).ne'
  have hu_dvr : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) = 1 := by
    have : IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) ((C.u : K) * (C.u⁻¹ : Kˣ)) = 1 := by
      rw [Units.mul_inv, map_one]
    rwa [map_mul, huinv_dvr, mul_one] at this
  have hu_vr : ValuationRing.valuation R K C.u = 1 := by
    have hle1 : (C.u : K) ∈ (algebraMap R K).range := by
      refine IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (R := R) (K := K) _
        fun p ↦ ?_
      have hp : p = IsDiscreteValuationRing.maximalIdeal R := by
        ext1; exact dvr_prime_eq_maximalIdeal p.asIdeal p.isPrime p.ne_bot
      rw [hp, hu_dvr]
    have hle2 : ((C.u⁻¹ : Kˣ) : K) ∈ (algebraMap R K).range := by
      refine IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (R := R) (K := K) _
        fun p ↦ ?_
      have hp : p = IsDiscreteValuationRing.maximalIdeal R := by
        ext1; exact dvr_prime_eq_maximalIdeal p.asIdeal p.isPrime p.ne_bot
      rw [hp, huinv_dvr]
    have hv1 : ValuationRing.valuation R K (C.u : K) ≤ 1 :=
      (ValuationRing.mem_integer_iff R K _).mpr hle1
    have hv2 : ValuationRing.valuation R K ((C.u⁻¹ : Kˣ) : K) ≤ 1 :=
      (ValuationRing.mem_integer_iff R K _).mpr hle2
    refine le_antisymm hv1 ?_
    have hmul : ValuationRing.valuation R K (C.u : K) *
        ValuationRing.valuation R K ((C.u⁻¹ : Kˣ) : K) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    by_contra hlt; push Not at hlt
    exact ((mul_le_of_le_one_right zero_le hv2).trans_lt hlt).ne hmul
  obtain ⟨hvr, hvs, hvt⟩ := variableChange_integral_of_unit_u W₁ C hu_vr
  obtain ⟨uR, huR⟩ := (ValuationRing.mem_integer_iff R K (C.u : K)).mp hu_vr.le
  obtain ⟨uRinv, huRinv⟩ := (ValuationRing.mem_integer_iff R K ((C.u⁻¹ : Kˣ) : K)).mp (by
    have hmul : ValuationRing.valuation R K (C.u : K) *
        ValuationRing.valuation R K ((C.u⁻¹ : Kˣ) : K) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [hu_vr, one_mul] at hmul; exact hmul.le)
  obtain ⟨rR, hrR⟩ := (ValuationRing.mem_integer_iff R K C.r).mp hvr
  obtain ⟨sR, hsR⟩ := (ValuationRing.mem_integer_iff R K C.s).mp hvs
  obtain ⟨tR, htR⟩ := (ValuationRing.mem_integer_iff R K C.t).mp hvt
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  let uUnit : Rˣ := ⟨uR, uRinv, hinj (by rw [map_mul, map_one, huR, huRinv, Units.mul_inv]),
    hinj (by rw [map_mul, map_one, huRinv, huR, Units.inv_mul])⟩
  let CR : WeierstrassCurve.VariableChange R := ⟨uUnit, rR, sR, tR⟩
  have hCR_map : CR.map (algebraMap R K) = C := by
    ext
    · exact huR
    · exact hrR
    · exact hsR
    · exact htR
  have hInt_eq : CR • integralModel R W₁ = integralModel R (C • W₁) := by
    have hK : (CR • integralModel R W₁).map (algebraMap R K) =
        (integralModel R (C • W₁)).map (algebraMap R K) := by
      rw [← WeierstrassCurve.map_variableChange, hCR_map]
      exact (congrArg (C • ·) (baseChange_integralModel_eq R W₁)).trans
        (baseChange_integralModel_eq R (C • W₁)).symm
    ext
    · exact hinj (congrArg WeierstrassCurve.a₁ hK)
    · exact hinj (congrArg WeierstrassCurve.a₂ hK)
    · exact hinj (congrArg WeierstrassCurve.a₃ hK)
    · exact hinj (congrArg WeierstrassCurve.a₄ hK)
    · exact hinj (congrArg WeierstrassCurve.a₆ hK)
  let Ck : WeierstrassCurve.VariableChange (IsLocalRing.ResidueField R) :=
    CR.map (IsLocalRing.residue R)
  have hRed_eq : Ck • W₁.reduction R = (C • W₁).reduction R := by
    simp only [WeierstrassCurve.reduction, Ck, WeierstrassCurve.map_variableChange, hInt_eq]
  have hGood : W₁.HasGoodReduction R ↔ (C • W₁).HasGoodReduction R := by
    rw [WeierstrassCurve.hasGoodReduction_iff, WeierstrassCurve.hasGoodReduction_iff, hΔ_eq]
    simp [h1, h2]
  have hc4_eq : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (C • W₁).c₄ =
      IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) W₁.c₄ := by
    rw [WeierstrassCurve.variableChange_c₄, map_mul, map_pow, huinv_dvr, one_pow, one_mul]
  have hMult : W₁.HasMultiplicativeReduction R ↔ (C • W₁).HasMultiplicativeReduction R := by
    rw [WeierstrassCurve.hasMultiplicativeReduction_iff,
      WeierstrassCurve.hasMultiplicativeReduction_iff, hΔ_eq, hc4_eq]
    simp [h1, h2]
  have hSplit : W₁.HasSplitMultiplicativeReduction R ↔
      (C • W₁).HasSplitMultiplicativeReduction R := by
    have hmap_poly : ∀ (W₀ : WeierstrassCurve K) [IsMinimal R W₀],
        Polynomial.map (algebraMap R (IsLocalRing.ResidueField R))
          (Polynomial.C (W₀.integralModel R).c₄ * Polynomial.X ^ 2 +
            Polynomial.C ((W₀.integralModel R).a₁ * (W₀.integralModel R).c₄) * Polynomial.X -
            Polynomial.C (54 * (W₀.integralModel R).b₆ -
              3 * (W₀.integralModel R).b₂ * (W₀.integralModel R).b₄ +
              (W₀.integralModel R).a₂ * (W₀.integralModel R).c₄)) =
        Polynomial.C (W₀.reduction R).c₄ * Polynomial.X ^ 2 +
          Polynomial.C ((W₀.reduction R).a₁ * (W₀.reduction R).c₄) * Polynomial.X -
          Polynomial.C (54 * (W₀.reduction R).b₆ -
            3 * (W₀.reduction R).b₂ * (W₀.reduction R).b₄ +
            (W₀.reduction R).a₂ * (W₀.reduction R).c₄) := by
      intro W₀ _
      have halg : algebraMap R (IsLocalRing.ResidueField R) = IsLocalRing.residue R := rfl
      rw [halg]
      simp [WeierstrassCurve.reduction, map_ofNat]
    constructor
    · intro hS
      have hM2 := hMult.mp hS.toHasMultiplicativeReduction
      refine @WeierstrassCurve.HasSplitMultiplicativeReduction.mk _ _ _ _ _ _ _ _ _ hM2 ?_
      have hs1 := hS.splitMultiplicativeReduction
      rw [hmap_poly W₁] at hs1
      rw [hmap_poly (C • W₁), ← hRed_eq]
      exact (splits_variableChange_iff (W₁.reduction R) Ck).mpr hs1
    · intro hS
      have hM1 := hMult.mpr hS.toHasMultiplicativeReduction
      refine @WeierstrassCurve.HasSplitMultiplicativeReduction.mk _ _ _ _ _ _ _ _ _ hM1 ?_
      have hs2 := hS.splitMultiplicativeReduction
      rw [hmap_poly (C • W₁), ← hRed_eq] at hs2
      rw [hmap_poly W₁]
      exact (splits_variableChange_iff (W₁.reduction R) Ck).mp hs2
  by_cases hg : W₁.HasGoodReduction R
  · have hg' : (C • W₁).HasGoodReduction R := hGood.mp hg
    rw [if_pos hg, if_pos hg']
    have _ : (W₁.reduction R).IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp hg
    have hcard : Nat.card ((C • W₁).reduction R).toAffine.Point =
        Nat.card (W₁.reduction R).toAffine.Point := by
      rw [← hRed_eq]
      exact card_affinePoint_variableChange (W₁.reduction R) Ck
    rw [hcard]
  · have hg' : ¬ (C • W₁).HasGoodReduction R := fun h ↦ hg (hGood.mpr h)
    rw [if_neg hg, if_neg hg']
    by_cases hs : W₁.HasSplitMultiplicativeReduction R
    · rw [if_pos hs, if_pos (hSplit.mp hs)]
    · rw [if_neg hs, if_neg (fun h ↦ hs (hSplit.mpr h))]
      by_cases hm : W₁.HasMultiplicativeReduction R
      · rw [if_pos hm, if_pos (hMult.mp hm)]
      · rw [if_neg hm, if_neg (fun h ↦ hm (hMult.mpr h))]


end BSDVarChangeLFunction

open WeierstrassCurve NumberField IsDedekindDomain in
open scoped Classical in
theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2.H1 := by
  intro E hEll C
  unfold WeierstrassCurve.LFunction
  congr 1
  funext p
  let R := p.adicCompletionIntegers ℚ
  let L := p.adicCompletion ℚ
  let W : WeierstrassCurve L := E.baseChange L
  let Cp : WeierstrassCurve.VariableChange L := C.map (algebraMap ℚ L)
  have hCE : (C • E).baseChange L = Cp • W := by
    simp only [WeierstrassCurve.baseChange, Cp, W, ← WeierstrassCurve.map_variableChange]
  change ((C • E).baseChange L).localEulerFactor R = W.localEulerFactor R
  rw [hCE]
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  congr 2
  let W₁ : WeierstrassCurve L := W.minimal R
  let W₂ : WeierstrassCurve L := (Cp • W).minimal R
  obtain ⟨Cw₁, hCw₁⟩ : ∃ Cw₁ : WeierstrassCurve.VariableChange L, W₁ = Cw₁ • W :=
    ⟨(W.exists_isMinimal R).choose, rfl⟩
  obtain ⟨Cw₂, hCw₂⟩ : ∃ Cw₂ : WeierstrassCurve.VariableChange L, W₂ = Cw₂ • (Cp • W) :=
    ⟨((Cp • W).exists_isMinimal R).choose, rfl⟩
  let Cdiff : WeierstrassCurve.VariableChange L := Cw₂ * Cp * Cw₁⁻¹
  have hDiff : Cdiff • W₁ = W₂ := by
    simp only [Cdiff, hCw₁, hCw₂, mul_smul, inv_smul_smul]
  have hEllW : W.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    change IsUnit (E.map (algebraMap ℚ L)).Δ
    rw [WeierstrassCurve.map_Δ]
    exact (E.isElliptic_iff.mp hEll).map _
  have hEll1 : W₁.IsElliptic := by
    rw [hCw₁, WeierstrassCurve.isElliptic_iff, WeierstrassCurve.variableChange_Δ]
    exact (Cw₁.u⁻¹.isUnit.pow 12).mul (W.isElliptic_iff.mp hEllW)
  have hMin1 : IsMinimal R W₁ := inferInstance
  have hMinDiff : IsMinimal R (Cdiff • W₁) := hDiff.symm ▸ inferInstance
  have hStep := @BSDVarChangeLFunction.localPolynomial_eq_of_isMinimal_variableChange
    R _ _ _ L _ _ _ W₁ hMin1 hEll1 Cdiff hMinDiff
  have haux : ∀ (A B : WeierstrassCurve L) [IsMinimal R A] [IsMinimal R B], A = B →
      (letI q : ℤ := Nat.card (IsLocalRing.ResidueField R)
       letI a : ℤ := q + 1 - (Nat.card (A.reduction R).toAffine.Point)
       if A.HasGoodReduction R then
         1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2
       else if A.HasSplitMultiplicativeReduction R then 1 - Polynomial.X
       else if A.HasMultiplicativeReduction R then 1 + Polynomial.X
       else 1) =
      (letI q : ℤ := Nat.card (IsLocalRing.ResidueField R)
       letI a : ℤ := q + 1 - (Nat.card (B.reduction R).toAffine.Point)
       if B.HasGoodReduction R then
         1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2
       else if B.HasSplitMultiplicativeReduction R then 1 - Polynomial.X
       else if B.HasMultiplicativeReduction R then 1 + Polynomial.X
       else 1) := by
    rintro A _ _ _ rfl; rfl
  unfold WeierstrassCurve.localPolynomial
  congr 1
  exact (@haux (Cdiff • W₁) W₂ hMinDiff inferInstance hDiff).symm.trans hStep.symm