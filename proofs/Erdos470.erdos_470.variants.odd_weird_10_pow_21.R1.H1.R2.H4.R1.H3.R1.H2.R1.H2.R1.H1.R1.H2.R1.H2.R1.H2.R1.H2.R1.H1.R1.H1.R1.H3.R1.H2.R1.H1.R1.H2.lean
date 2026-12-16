import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1

/-!
# Pure AM-GM refutation of the Erdos 470 odd weird box M = 164209305 with 5 primes >= 87

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2`.

Here `n = M * p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5 < 10^21` with
`M = 3 * 5 * 13 * 19 * 23 * 41 * 47 = 164209305`, `sigma(M) = 325140480`, and
`87 <= p1 < p2 < p3 < p4 < p5` odd primes with `e_i >= 1`.
Dropping `p5` gives the proper divisor `d = M * p1 * p2 * p3 * p4`. Since `M * 361^5 >= 10^21`
and `p4 < p5`, we obtain `p1 * p2 * p3 * p4 < 361^4`. Pure natural-number 4-variable AM-GM
then yields `sigma(d) >= 2 * d` (since `325140480 * 365 > 2 * 164209305 * 361`), contradicting
`d.Deficient`.
-/

namespace Erdos470B2H2

open ArithmeticFunction

private def M : ℕ := 164209305

private lemma amgm2 (a b : ℕ) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((a : ℤ) - b)]

private lemma amgm4 (a1 a2 a3 a4 : ℕ) :
    256 * (a1 * a2 * a3 * a4) ≤ (a1 + a2 + a3 + a4) ^ 4 := by
  let u := a1 + a2
  let v := a3 + a4
  have hu : 4 * (a1 * a2) ≤ u ^ 2 := amgm2 a1 a2
  have hv : 4 * (a3 * a4) ≤ v ^ 2 := amgm2 a3 a4
  have h1 : 16 * (a1 * a2 * a3 * a4) ≤ (u * v) ^ 2 := by
    have hmul := Nat.mul_le_mul hu hv
    have hl : 4 * (a1 * a2) * (4 * (a3 * a4)) = 16 * (a1 * a2 * a3 * a4) := by ring
    have hr : u ^ 2 * v ^ 2 = (u * v) ^ 2 := by ring
    rwa [hl, hr] at hmul
  have huv : 4 * (u * v) ≤ (u + v) ^ 2 := amgm2 u v
  have huv2 : (4 * (u * v)) ^ 2 ≤ ((u + v) ^ 2) ^ 2 := Nat.pow_le_pow_left huv 2
  have hsum : u + v = a1 + a2 + a3 + a4 := by dsimp only [u, v]; ring
  rw [hsum] at huv2
  have h16 := Nat.mul_le_mul_left 16 h1
  have hlhs : 16 * (16 * (a1 * a2 * a3 * a4)) = 256 * (a1 * a2 * a3 * a4) := by ring
  have hmid : 16 * (u * v) ^ 2 = (4 * (u * v)) ^ 2 := by ring
  have hrhs : ((a1 + a2 + a3 + a4) ^ 2) ^ 2 = (a1 + a2 + a3 + a4) ^ 4 := by ring
  rw [hlhs, hmid] at h16
  rw [hrhs] at huv2
  exact h16.trans huv2

private lemma step_succ (x p e : ℕ) : x * p + (x * e + p) ≤ (x + 1) * (p + e) := by
  nlinarith

private lemma prod_succ_ge_4 (q1 q2 q3 q4 : ℕ) :
    q1 * q2 * q3 * q4 + (q2 * q3 * q4 + q1 * q3 * q4 + q1 * q2 * q4 + q1 * q2 * q3) ≤
      (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
  have h2 : q3 * q4 + (q3 * 1 + q4) ≤ (q3 + 1) * (q4 + 1) := step_succ q3 q4 1
  have h3 : q2 * (q3 * q4) + (q2 * (q3 * 1 + q4) + q3 * q4) ≤
      (q2 + 1) * ((q3 + 1) * (q4 + 1)) :=
    (step_succ q2 (q3 * q4) (q3 * 1 + q4)).trans (Nat.mul_le_mul_left _ h2)
  have h4 : q1 * (q2 * (q3 * q4)) +
      (q1 * (q2 * (q3 * 1 + q4) + q3 * q4) + q2 * (q3 * q4)) ≤
      (q1 + 1) * ((q2 + 1) * ((q3 + 1) * (q4 + 1))) :=
    (step_succ q1 _ _).trans (Nat.mul_le_mul_left _ h3)
  have hl : q1 * (q2 * (q3 * q4)) +
      (q1 * (q2 * (q3 * 1 + q4) + q3 * q4) + q2 * (q3 * q4)) =
      q1 * q2 * q3 * q4 + (q2 * q3 * q4 + q1 * q3 * q4 + q1 * q2 * q4 + q1 * q2 * q3) := by
    ring
  have hr : (q1 + 1) * ((q2 + 1) * ((q3 + 1) * (q4 + 1))) =
      (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by ring
  rwa [hl, hr] at h4

private lemma contra_4 {M_val S_M B q1 q2 q3 q4 q5 : ℕ}
    (hM : 0 < M_val) (hB : 0 < B)
    (hMB : 10 ^ 21 ≤ M_val * B ^ 5)
    (hSM : 2 * B * M_val ≤ (B + 4) * S_M)
    (hq1 : 0 < q1) (h12 : q1 ≤ q2) (h23 : q2 ≤ q3) (h34 : q3 ≤ q4) (h45 : q4 ≤ q5)
    (hbound : M_val * (q1 * q2 * q3 * q4 * q5) < 10 ^ 21)
    (hdef : S_M * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) <
      2 * (M_val * (q1 * q2 * q3 * q4))) : False := by
  let P := q1 * q2 * q3 * q4
  have hPpos : 0 < P := by
    dsimp only [P]
    have : 0 < q2 := by omega
    have : 0 < q3 := by omega
    have : 0 < q4 := by omega
    positivity
  have hPq5 : P * q5 < B ^ 5 :=
    Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hbound hMB)
  have hPleq5 : P ≤ q5 ^ 4 := by
    have h1 : q1 ≤ q5 := by omega
    have h2 : q2 ≤ q5 := by omega
    have h3 : q3 ≤ q5 := by omega
    have h4 : q4 ≤ q5 := by omega
    calc P = q1 * q2 * q3 * q4 := rfl
      _ ≤ q5 * q5 * q5 * q5 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
      _ = q5 ^ 4 := by ring
  have hP5 : P ^ 5 < (B ^ 4) ^ 5 := by
    calc P ^ 5 = P ^ 4 * P := by ring
      _ ≤ P ^ 4 * q5 ^ 4 := Nat.mul_le_mul_left _ hPleq5
      _ = (P * q5) ^ 4 := by ring
      _ < (B ^ 5) ^ 4 := Nat.pow_lt_pow_left hPq5 (by decide)
      _ = (B ^ 4) ^ 5 := by ring
  have hPB : P < B ^ 4 := lt_of_pow_lt_pow_left₀ 5 (Nat.zero_le _) hP5
  let t1 := q2 * q3 * q4
  let t2 := q1 * q3 * q4
  let t3 := q1 * q2 * q4
  let t4 := q1 * q2 * q3
  let E := t1 + t2 + t3 + t4
  have htprod : t1 * t2 * t3 * t4 = P ^ 3 := by
    dsimp only [t1, t2, t3, t4, P]; ring
  have ham := amgm4 t1 t2 t3 t4
  rw [htprod] at ham
  have h4P : (4 * P) ^ 4 < (B * E) ^ 4 := by
    calc (4 * P) ^ 4 = 256 * P ^ 3 * P := by ring
      _ < 256 * P ^ 3 * B ^ 4 := Nat.mul_lt_mul_of_pos_left hPB (by positivity)
      _ ≤ E ^ 4 * B ^ 4 := Nat.mul_le_mul_right _ ham
      _ = (B * E) ^ 4 := by ring
  have hBE : 4 * P < B * E := lt_of_pow_lt_pow_left₀ 4 (Nat.zero_le _) h4P
  have hprod_ge : P + E ≤ (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) :=
    prod_succ_ge_4 q1 q2 q3 q4
  have hBP : (B + 4) * P < B * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) := by
    calc (B + 4) * P = B * P + 4 * P := by ring
      _ < B * P + B * E := Nat.add_lt_add_left hBE _
      _ = B * (P + E) := by ring
      _ ≤ B * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) :=
          Nat.mul_le_mul_left B hprod_ge
  have hSMpos : 0 < S_M := by
    by_contra h0
    have hSM0 : S_M = 0 := by omega
    rw [hSM0, mul_zero] at hSM
    have : 0 < 2 * B * M_val := by positivity
    omega
  have hfin : B * (2 * (M_val * P)) <
      B * (S_M * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1))) := by
    calc B * (2 * (M_val * P)) = (2 * B * M_val) * P := by ring
      _ ≤ (B + 4) * S_M * P := Nat.mul_le_mul_right P hSM
      _ = S_M * ((B + 4) * P) := by ring
      _ < S_M * (B * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1))) :=
          Nat.mul_lt_mul_of_pos_left hBP hSMpos
      _ = B * (S_M * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1))) := by ring
  have hlt := Nat.lt_of_mul_lt_mul_left hfin
  dsimp only [P] at hlt
  omega

private lemma sigma_M_eq : sigma 1 M = 325140480 := by
  have hM : M = 3 * 5 * 13 * 19 * 23 * 41 * 47 := by norm_num [M]
  rw [hM]
  have hm := ArithmeticFunction.isMultiplicative_sigma (k := 1)
  rw [hm.map_mul_of_coprime (by norm_num),
      hm.map_mul_of_coprime (by norm_num),
      hm.map_mul_of_coprime (by norm_num),
      hm.map_mul_of_coprime (by norm_num),
      hm.map_mul_of_coprime (by norm_num),
      hm.map_mul_of_coprime (by norm_num)]
  have sp : ∀ p : ℕ, p.Prime → sigma 1 p = p + 1 := fun p hp => by
    have := sigma_one_apply_prime_pow (i := 1) hp
    simp only [pow_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
               zero_add, pow_zero] at this
    omega
  rw [sp 3 (by norm_num), sp 5 (by norm_num), sp 13 (by norm_num),
      sp 19 (by norm_num), sp 23 (by norm_num), sp 41 (by norm_num),
      sp 47 (by norm_num)]
  norm_num

private lemma coprime_M_of_prime_ge_87 {p : ℕ} (hp : p.Prime) (hp87 : 87 ≤ p) :
    Nat.Coprime M p := by
  rw [Nat.coprime_comm]
  apply hp.coprime_iff_not_dvd.mpr
  intro hdvd
  have hM : M = 3 * (5 * (13 * (19 * (23 * (41 * 47))))) := by norm_num [M]
  rw [hM] at hdvd
  rcases hp.dvd_mul.mp hdvd with h | hrest
  · have := Nat.le_of_dvd (by omega) h; omega
  rcases hp.dvd_mul.mp hrest with h | hrest
  · have := Nat.le_of_dvd (by omega) h; omega
  rcases hp.dvd_mul.mp hrest with h | hrest
  · have := Nat.le_of_dvd (by omega) h; omega
  rcases hp.dvd_mul.mp hrest with h | hrest
  · have := Nat.le_of_dvd (by omega) h; omega
  rcases hp.dvd_mul.mp hrest with h | hrest
  · have := Nat.le_of_dvd (by omega) h; omega
  rcases hp.dvd_mul.mp hrest with h | h
  · have := Nat.le_of_dvd (by omega) h; omega
  · have := Nat.le_of_dvd (by omega) h; omega

private lemma main_contra
    {p1 p2 p3 p4 p5 e1 e2 e3 e4 e5 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (h87 : 87 ≤ p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (hlt : M * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) < 10 ^ 21)
    (hdef_all : ∀ d ∈ (M * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5)).properDivisors,
      d.Deficient) : False := by
  let d := M * (p1 * p2 * p3 * p4)
  let rem := p1 ^ (e1 - 1) * p2 ^ (e2 - 1) * p3 ^ (e3 - 1) * p4 ^ (e4 - 1) * p5 ^ e5
  have hfac : M * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) = d * rem := by
    have h1 : p1 * p1 ^ (e1 - 1) = p1 ^ e1 := by rw [← pow_succ', Nat.sub_add_cancel he1]
    have h2 : p2 * p2 ^ (e2 - 1) = p2 ^ e2 := by rw [← pow_succ', Nat.sub_add_cancel he2]
    have h3 : p3 * p3 ^ (e3 - 1) = p3 ^ e3 := by rw [← pow_succ', Nat.sub_add_cancel he3]
    have h4 : p4 * p4 ^ (e4 - 1) = p4 ^ e4 := by rw [← pow_succ', Nat.sub_add_cancel he4]
    dsimp only [d, rem]
    calc
      M * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5)
          = M * ((p1 * p1 ^ (e1 - 1)) * (p2 * p2 ^ (e2 - 1)) *
              (p3 * p3 ^ (e3 - 1)) * (p4 * p4 ^ (e4 - 1)) * p5 ^ e5) := by rw [h1, h2, h3, h4]
      _ = M * (p1 * p2 * p3 * p4) *
            (p1 ^ (e1 - 1) * p2 ^ (e2 - 1) * p3 ^ (e3 - 1) * p4 ^ (e4 - 1) * p5 ^ e5) := by ring
  have hd_pos : 0 < d := by
    have hMpos : 0 < M := by norm_num [M]
    have := hp1.pos; have := hp2.pos; have := hp3.pos; have := hp4.pos
    dsimp only [d]; positivity
  have hrem_gt1 : 1 < rem := by
    have h5 : 1 < p5 ^ e5 := by
      have : 2 ≤ p5 := hp5.two_le
      have : p5 ≤ p5 ^ e5 := by
        calc p5 = p5 ^ 1 := (pow_one p5).symm
          _ ≤ p5 ^ e5 := Nat.pow_le_pow_right hp5.pos he5
      omega
    have h1 : 0 < p1 ^ (e1 - 1) := pow_pos hp1.pos _
    have h2 : 0 < p2 ^ (e2 - 1) := pow_pos hp2.pos _
    have h3 : 0 < p3 ^ (e3 - 1) := pow_pos hp3.pos _
    have h4 : 0 < p4 ^ (e4 - 1) := pow_pos hp4.pos _
    have hprod_pos : 0 < p1 ^ (e1 - 1) * p2 ^ (e2 - 1) * p3 ^ (e3 - 1) * p4 ^ (e4 - 1) := by
      positivity
    calc 1 < p5 ^ e5 := h5
      _ = 1 * p5 ^ e5 := (one_mul _).symm
      _ ≤ (p1 ^ (e1 - 1) * p2 ^ (e2 - 1) * p3 ^ (e3 - 1) * p4 ^ (e4 - 1)) * p5 ^ e5 :=
          Nat.mul_le_mul_right _ hprod_pos
  have hd_mem : d ∈ (M * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5)).properDivisors := by
    rw [Nat.mem_properDivisors, hfac]
    exact ⟨⟨rem, rfl⟩, lt_mul_of_one_lt_right hd_pos hrem_gt1⟩
  have hd_def : d.Deficient := hdef_all d hd_mem
  have hsig_lt : sigma 1 d < 2 * d := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at hd_def
    omega
  have hcM1 := coprime_M_of_prime_ge_87 hp1 h87
  have hcM2 := coprime_M_of_prime_ge_87 hp2 (by omega)
  have hcM3 := coprime_M_of_prime_ge_87 hp3 (by omega)
  have hcM4 := coprime_M_of_prime_ge_87 hp4 (by omega)
  have hcp : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → Nat.Coprime a b :=
    fun ha hb hab => (Nat.coprime_primes ha hb).mpr (by omega)
  have hsig_d : sigma 1 d = 325140480 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) := by
    have hd_assoc : d = M * p1 * p2 * p3 * p4 := by dsimp only [d]; ring
    rw [hd_assoc]
    have hm := ArithmeticFunction.isMultiplicative_sigma (k := 1)
    have hc2 : Nat.Coprime (M * p1) p2 := hcM2.mul_left (hcp hp1 hp2 h12)
    have hc3 : Nat.Coprime (M * p1 * p2) p3 :=
      (hcM3.mul_left (hcp hp1 hp3 (by omega))).mul_left (hcp hp2 hp3 h23)
    have hc4 : Nat.Coprime (M * p1 * p2 * p3) p4 :=
      ((hcM4.mul_left (hcp hp1 hp4 (by omega))).mul_left (hcp hp2 hp4 (by omega))).mul_left
        (hcp hp3 hp4 h34)
    have sp : ∀ p : ℕ, p.Prime → sigma 1 p = p + 1 := fun p hp => by
      have := sigma_one_apply_prime_pow (i := 1) hp
      simp only [pow_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
                 zero_add, pow_zero] at this
      omega
    rw [hm.map_mul_of_coprime hc4, hm.map_mul_of_coprime hc3,
        hm.map_mul_of_coprime hc2, hm.map_mul_of_coprime hcM1,
        sigma_M_eq, sp p1 hp1, sp p2 hp2, sp p3 hp3, sp p4 hp4]
    ring
  rw [hsig_d] at hsig_lt
  have hbound : M * (p1 * p2 * p3 * p4 * p5) < 10 ^ 21 := by
    have hpow : ∀ p e : ℕ, p.Prime → 1 ≤ e → p ≤ p ^ e := fun p e hp he => by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
    have hprod : p1 * p2 * p3 * p4 * p5 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by
      gcongr
      · exact hpow p1 e1 hp1 he1
      · exact hpow p2 e2 hp2 he2
      · exact hpow p3 e3 hp3 he3
      · exact hpow p4 e4 hp4 he4
      · exact hpow p5 e5 hp5 he5
    exact lt_of_le_of_lt (Nat.mul_le_mul_left M hprod) hlt
  exact contra_4 (M_val := M) (S_M := 325140480) (B := 361)
    (by norm_num [M]) (by norm_num) (by norm_num [M]) (by norm_num [M])
    hp1.pos h12.le h23.le h34.le h45.le hbound hsig_lt

end Erdos470B2H2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro xs ys hfits _
  dsimp only
  intro hlt _ hdef_all
  obtain ⟨hxs_f2, hys_fold, hys_len⟩ := hfits
  rcases xs with _ | ⟨x1, xs1⟩; · cases hxs_f2
  rcases List.forall₂_cons.mp hxs_f2 with ⟨hx1, hxs1⟩
  rcases xs1 with _ | ⟨x2, xs2⟩; · cases hxs1
  rcases List.forall₂_cons.mp hxs1 with ⟨hx2, hxs2⟩
  rcases xs2 with _ | ⟨x3, xs3⟩; · cases hxs2
  rcases List.forall₂_cons.mp hxs2 with ⟨hx3, hxs3⟩
  rcases xs3 with _ | ⟨x4, xs4⟩; · cases hxs3
  rcases List.forall₂_cons.mp hxs3 with ⟨hx4, hxs4⟩
  rcases xs4 with _ | ⟨x5, xs5⟩; · cases hxs4
  rcases List.forall₂_cons.mp hxs4 with ⟨hx5, hxs5⟩
  rcases xs5 with _ | ⟨x6, xs6⟩; · cases hxs5
  rcases List.forall₂_cons.mp hxs5 with ⟨hx6, hxs6⟩
  rcases xs6 with _ | ⟨x7, xs7⟩; · cases hxs6
  rcases List.forall₂_cons.mp hxs6 with ⟨hx7, hxs7⟩
  rcases xs7 with _ | ⟨_, _⟩; swap; · cases hxs7
  rcases x1 with ⟨q1, a1⟩; rcases x2 with ⟨q2, a2⟩; rcases x3 with ⟨q3, a3⟩
  rcases x4 with ⟨q4, a4⟩; rcases x5 with ⟨q5, a5⟩; rcases x6 with ⟨q6, a6⟩
  rcases x7 with ⟨q7, a7⟩
  have hq1 : q1 = 3 := hx1.2.1.symm; have ha1 : a1 = 1 := (hx1.2.2.2 rfl).symm
  have hq2 : q2 = 5 := hx2.2.1.symm; have ha2 : a2 = 1 := (hx2.2.2.2 rfl).symm
  have hq3 : q3 = 13 := hx3.2.1.symm; have ha3 : a3 = 1 := (hx3.2.2.2 rfl).symm
  have hq4 : q4 = 19 := hx4.2.1.symm; have ha4 : a4 = 1 := (hx4.2.2.2 rfl).symm
  have hq5 : q5 = 23 := hx5.2.1.symm; have ha5 : a5 = 1 := (hx5.2.2.2 rfl).symm
  have hq6 : q6 = 41 := hx6.2.1.symm; have ha6 : a6 = 1 := (hx6.2.2.2 rfl).symm
  have hq7 : q7 = 47 := hx7.2.1.symm; have ha7 : a7 = 1 := (hx7.2.2.2 rfl).symm
  subst hq1; subst ha1; subst hq2; subst ha2; subst hq3; subst ha3
  subst hq4; subst ha4; subst hq5; subst ha5; subst hq6; subst ha6
  subst hq7; subst ha7
  rcases ys with _ | ⟨⟨p1, e1⟩, _ | ⟨⟨p2, e2⟩, _ | ⟨⟨p3, e3⟩, _ | ⟨⟨p4, e4⟩,
      _ | ⟨⟨p5, e5⟩, ys_rest⟩⟩⟩⟩⟩
  · simp at hys_len
  · simp at hys_len
  · simp at hys_len
  · simp at hys_len
  · simp at hys_len
  rcases ys_rest with _ | ⟨_, _⟩; swap; · simp at hys_len
  dsimp only [List.foldr] at hys_fold
  obtain ⟨h87_p1, _, hp1, _, he1, hys_fold⟩ := hys_fold
  obtain ⟨hp1_p2, _, hp2, _, he2, hys_fold⟩ := hys_fold
  obtain ⟨hp2_p3, _, hp3, _, he3, hys_fold⟩ := hys_fold
  obtain ⟨hp3_p4, _, hp4, _, he4, hys_fold⟩ := hys_fold
  obtain ⟨hp4_p5, _, hp5, _, he5, _⟩ := hys_fold
  have hn_eq : (([(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (41, 1), (47, 1)] ++
      [(p1, e1), (p2, e2), (p3, e3), (p4, e4), (p5, e5)]).map
      (fun x : ℕ × ℕ => x.1 ^ x.2)).prod =
      Erdos470B2H2.M * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
               List.prod_cons, List.prod_nil, mul_one, Erdos470B2H2.M]
    ring
  rw [hn_eq] at hlt hdef_all
  exact Erdos470B2H2.main_contra hp1 hp2 hp3 hp4 hp5 h87_p1
    (by omega) (by omega) (by omega) (by omega) he1 he2 he3 he4 he5 hlt hdef_all
