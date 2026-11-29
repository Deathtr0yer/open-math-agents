import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1
-- Credit: @Deathtr0yer

/-!
# Schwarz-reflection and untwisted-split reduction for additive twists

Reduces `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1` (absolute convergence on
`Re s > 3/2` plus entire strip-bounded continuations of all completed rational additive twists
`Λ(r, s)`) to three cleaner hypotheses:
- `H1`: absolute convergence `LSeriesSummable` on `Re s > 3/2` (already known from Hasse's bound);
- `H2`: entire strip-bounded continuation of the untwisted completed Hasse--Weil L-function (`r = 0`);
- `H3`: entire strip-bounded continuations of proper half-range additive twists (`0 < r ≤ 1/2`).

Because the Dirichlet coefficients `E.LFunction n : ℤ` are real, shifting `r` modulo `1` reduces
to `r' ∈ [0, 1)`, and for `1/2 < r' < 1` the Schwarz reflection `L*(s) = conj (L (conj s))` of the
entire strip-bounded continuation at `1 - r' ∈ (0, 1/2)` gives the entire strip-bounded
continuation at `r'`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R2

open Complex Filter
open scoped Topology

/-- Absolute convergence of the elliptic L-series on `Re s > 3/2`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s

/-- Entire, strip-bounded continuation of the untwisted completed Hasse--Weil L-function (`r = 0`). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∃ M : ℝ, ∀ s : ℂ, s.re ∈ Set.Icc (0 : ℝ) 2 → ‖L s‖ ≤ M) ∧
      ∀ s : ℂ, 3 / 2 < s.re →
        L s = ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
          LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ)) s

/-- Entire, strip-bounded continuations of proper half-range additive twists (`0 < r ≤ 1/2`). -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∀ r : ℚ, 0 < r → r ≤ 1 / 2 → ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∃ M : ℝ, ∀ s : ℂ, s.re ∈ Set.Icc (0 : ℝ) 2 → ‖L s‖ ≤ M) ∧
      ∀ s : ℂ, 3 / 2 < s.re →
        L s = ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
          LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ))) s

lemma exp_twist_int_shift (n : ℕ) (r : ℚ) (k : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * n * (((r + k : ℚ) : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ)) := by
  have h : 2 * Real.pi * Complex.I * n * (((r + k : ℚ) : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ) +
        ((n * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma schwarz_differentiable {L : ℂ → ℂ} (hL : Differentiable ℂ L) :
    Differentiable ℂ (fun s : ℂ ↦ starRingEnd ℂ (L (starRingEnd ℂ s))) := by
  intro z₀
  have hd : HasDerivAt L (deriv L (starRingEnd ℂ z₀)) (starRingEnd ℂ z₀) :=
    (hL (starRingEnd ℂ z₀)).hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  refine HasDerivAt.differentiableAt (f' := starRingEnd ℂ (deriv L (starRingEnd ℂ z₀))) ?_
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hconj_nhds : Tendsto (starRingEnd ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (Complex.continuous_conj.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using ht
  have hcomp := (Complex.continuous_conj.tendsto _).comp (hd.comp hconj_nhds)
  refine hcomp.congr fun t ↦ ?_
  simp only [Function.comp_apply, smul_eq_mul, map_mul, map_inv₀, map_sub, map_add,
    starRingEnd_self_apply]

lemma conj_cpow_of_pos {c : ℝ} (hc : 0 < c) (s : ℂ) :
    starRingEnd ℂ ((c : ℂ) ^ (starRingEnd ℂ s)) = (c : ℂ) ^ s := by
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [Complex.cpow_def_of_ne_zero hc0, Complex.cpow_def_of_ne_zero hc0,
    ← Complex.exp_conj, map_mul, ← Complex.ofReal_log hc.le, Complex.conj_ofReal,
    RingHomCompTriple.comp_apply, RingHom.id_apply]

lemma norm_exp_twist (n : ℕ) (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * n * (r : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (2 * Real.pi * Complex.I * n * (r : ℂ)).re = 0 := by
    simp
  rw [hre, Real.exp_zero]

lemma conj_LSeries_twist (a : ℕ → ℤ) (r : ℚ) (s : ℂ) :
    starRingEnd ℂ (LSeries (fun n : ℕ ↦ (a n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ))) (starRingEnd ℂ s)) =
      LSeries (fun n : ℕ ↦ (a n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * n * (((1 - r : ℚ) : ℝ) : ℂ))) s := by
  unfold LSeries
  rw [show starRingEnd ℂ (∑' n, LSeries.term (fun n : ℕ ↦ (a n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ))) (starRingEnd ℂ s) n) =
      Complex.conjCLE (∑' n, LSeries.term (fun n : ℕ ↦ (a n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ))) (starRingEnd ℂ s) n) from rfl,
    Complex.conjCLE.map_tsum]
  congr 1
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn.ne', LSeries.term_of_ne_zero hn.ne']
    change starRingEnd ℂ ((a n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ)) / (n : ℂ) ^ (starRingEnd ℂ s)) = _
    rw [map_div₀, map_mul, map_intCast, ← Complex.exp_conj]
    have hden : starRingEnd ℂ ((n : ℂ) ^ (starRingEnd ℂ s)) = (n : ℂ) ^ s := by
      have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      simpa using conj_cpow_of_pos hn' s
    rw [hden]
    congr 2
    have hper : Complex.exp (-(n : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
      simpa using Complex.exp_int_mul_two_pi_mul_I (-(n : ℤ))
    have hexp : starRingEnd ℂ (2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ)) =
        2 * Real.pi * Complex.I * n * (((1 - r : ℚ) : ℝ) : ℂ) +
          -(n : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast]
      push_cast
      ring
    rw [hexp, Complex.exp_add, hper, mul_one]

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1.H1 := by
  intro hconv huntw hhalf E hE
  refine ⟨@hconv E hE, fun r ↦ ?_⟩
  set r' : ℚ := r - ⌊r⌋ with hr'
  have hr0 : 0 ≤ r' := Int.fract_nonneg r
  have hr1 : r' < 1 := Int.fract_lt_one r
  have hr_eq : r = r' + (⌊r⌋ : ℤ) := by rw [hr']; ring
  have hshift : ∀ s : ℂ,
      LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ))) s =
      LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * n * ((r' : ℝ) : ℂ))) s := fun s ↦ by
    congr 1; funext n; rw [hr_eq, exp_twist_int_shift]
  rcases eq_or_lt_of_le hr0 with hr_zero | hr_pos
  · obtain ⟨L, hLd, hM, hLeq⟩ := @huntw E hE
    refine ⟨L, hLd, hM, fun s hs ↦ ?_⟩
    rw [hshift s, ← hr_zero, hLeq s hs]
    congr 2
    funext n
    simp
  · by_cases hle : r' ≤ 1 / 2
    · obtain ⟨L, hLd, hM, hLeq⟩ := @hhalf E hE r' hr_pos hle
      refine ⟨L, hLd, hM, fun s hs ↦ ?_⟩
      rw [hshift s, hLeq s hs]
    · push Not at hle
      set r'' : ℚ := 1 - r' with hr''
      have hr''0 : 0 < r'' := by linarith
      have hr''le : r'' ≤ 1 / 2 := by linarith
      obtain ⟨L, hLd, ⟨M, hM⟩, hLeq⟩ := @hhalf E hE r'' hr''0 hr''le
      let Lstar : ℂ → ℂ := fun s ↦ starRingEnd ℂ (L (starRingEnd ℂ s))
      refine ⟨Lstar, schwarz_differentiable hLd, ⟨M, fun s hs ↦ ?_⟩, fun s hs ↦ ?_⟩
      · simp only [Lstar, Complex.norm_conj]
        exact hM (starRingEnd ℂ s) (by simpa using hs)
      · have hs' : 3 / 2 < (starRingEnd ℂ s).re := by simpa using hs
        have hval := hLeq (starRingEnd ℂ s) hs'
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        have hcpow : starRingEnd ℂ (((2 * Real.pi : ℝ) : ℂ) ^ (-(starRingEnd ℂ s))) =
            ((2 * Real.pi : ℝ) : ℂ) ^ (-s) := by
          rw [← map_neg (starRingEnd ℂ)]
          exact conj_cpow_of_pos h2pi (-s)
        have hGam : starRingEnd ℂ (Complex.Gamma (starRingEnd ℂ s)) = Complex.Gamma s := by
          rw [Complex.Gamma_conj, RingHomCompTriple.comp_apply, RingHom.id_apply]
        have hser := conj_LSeries_twist E.LFunction r'' s
        have hr''_inv : 1 - r'' = r' := by rw [hr'']; ring
        rw [hr''_inv] at hser
        simp only [Lstar, hval, map_mul, hcpow, hGam, hser, hshift s]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R2
