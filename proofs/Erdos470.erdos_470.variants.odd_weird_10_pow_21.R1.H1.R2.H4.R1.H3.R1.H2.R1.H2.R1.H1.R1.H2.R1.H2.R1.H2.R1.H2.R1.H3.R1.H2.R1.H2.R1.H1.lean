import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-!
# Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21...H1`

We reduce the box with `23^e23` (`e23 >= 1`) and `25 <= p1 < ... < p7` to the closed box with
`e23 = 1` and `33 <= p1` via pure AM-GM abundancy bounds on proper divisors (no search tree).
When `e23 = 1` and `33 <= p1`, we apply the hypothesis directly. Otherwise either `2 <= e23`,
or `e23 = 1` with `p1 = 29`, or `e23 = 1` with `p1 = 31` (the only odd primes in `[25, 32]`).
In each remaining case, dropping `p7` yields a proper divisor `d` of `n` whose abundancy exceeds
`2` by 5- or 6-variable AM-GM, contradicting `d.Deficient`.
-/

namespace OMA.P_Erdos470_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1

private lemma amgm3 (u v w : ℕ) : 27 * (u * v * w) ≤ (u + v + w) ^ 3 := by
  zify
  have hid :
      2 * ((u + v + w : ℤ) ^ 3 - 27 * u * v * w) =
        (u + v + w : ℤ) * (((u : ℤ) - v) ^ 2 + ((v : ℤ) - w) ^ 2 + ((w : ℤ) - u) ^ 2) +
          6 * ((u : ℤ) * ((v : ℤ) - w) ^ 2 + (v : ℤ) * ((w : ℤ) - u) ^ 2 +
            (w : ℤ) * ((u : ℤ) - v) ^ 2) := by
    ring
  have hnn : 0 ≤ (u + v + w : ℤ) *
        (((u : ℤ) - v) ^ 2 + ((v : ℤ) - w) ^ 2 + ((w : ℤ) - u) ^ 2) +
      6 * ((u : ℤ) * ((v : ℤ) - w) ^ 2 + (v : ℤ) * ((w : ℤ) - u) ^ 2 +
        (w : ℤ) * ((u : ℤ) - v) ^ 2) := by
    positivity
  linarith

private lemma amgm2 (a b : ℕ) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((a : ℤ) - b)]

private lemma amgm6 (a1 a2 a3 a4 a5 a6 : ℕ) :
    46656 * (a1 * a2 * a3 * a4 * a5 * a6) ≤ (a1 + a2 + a3 + a4 + a5 + a6) ^ 6 := by
  let u := a1 + a2
  let v := a3 + a4
  let w := a5 + a6
  have hu : 4 * (a1 * a2) ≤ u ^ 2 := amgm2 a1 a2
  have hv : 4 * (a3 * a4) ≤ v ^ 2 := amgm2 a3 a4
  have hw : 4 * (a5 * a6) ≤ w ^ 2 := amgm2 a5 a6
  have hprod : 64 * (a1 * a2 * a3 * a4 * a5 * a6) ≤ u ^ 2 * v ^ 2 * w ^ 2 := by
    have h1 : (4 * (a1 * a2)) * (4 * (a3 * a4)) ≤ u ^ 2 * v ^ 2 := Nat.mul_le_mul hu hv
    have h2 : (4 * (a1 * a2)) * (4 * (a3 * a4)) * (4 * (a5 * a6)) ≤ u ^ 2 * v ^ 2 * w ^ 2 :=
      Nat.mul_le_mul h1 hw
    have heq : (4 * (a1 * a2)) * (4 * (a3 * a4)) * (4 * (a5 * a6)) =
        64 * (a1 * a2 * a3 * a4 * a5 * a6) := by ring
    rwa [heq] at h2
  have h3 : 27 * (u * v * w) ≤ (u + v + w) ^ 3 := amgm3 u v w
  have h3sq : (27 * (u * v * w)) ^ 2 ≤ ((u + v + w) ^ 3) ^ 2 := Nat.pow_le_pow_left h3 2
  have hsum : u + v + w = a1 + a2 + a3 + a4 + a5 + a6 := by dsimp only [u, v, w]; ring
  rw [hsum] at h3sq
  have hmul : 729 * (64 * (a1 * a2 * a3 * a4 * a5 * a6)) ≤ 729 * (u ^ 2 * v ^ 2 * w ^ 2) :=
    Nat.mul_le_mul_left 729 hprod
  have hlhs : 729 * (64 * (a1 * a2 * a3 * a4 * a5 * a6)) =
      46656 * (a1 * a2 * a3 * a4 * a5 * a6) := by ring
  have hmid : 729 * (u ^ 2 * v ^ 2 * w ^ 2) = (27 * (u * v * w)) ^ 2 := by ring
  have hrhs : ((a1 + a2 + a3 + a4 + a5 + a6) ^ 3) ^ 2 = (a1 + a2 + a3 + a4 + a5 + a6) ^ 6 := by
    ring
  rw [hlhs, hmid] at hmul
  rw [hrhs] at h3sq
  exact hmul.trans h3sq

private lemma amgm5 (a1 a2 a3 a4 a5 : ℕ) :
    3125 * (a1 * a2 * a3 * a4 * a5) ≤ (a1 + a2 + a3 + a4 + a5) ^ 5 := by
  let S := a1 + a2 + a3 + a4 + a5
  rcases Nat.eq_zero_or_pos S with hS0 | hSpos
  · have ha1 : a1 = 0 := by omega
    simp [ha1]
  · have h6 := amgm6 (5 * a1) (5 * a2) (5 * a3) (5 * a4) (5 * a5) S
    have hsum : 5 * a1 + 5 * a2 + 5 * a3 + 5 * a4 + 5 * a5 + S = 6 * S := by
      dsimp only [S]; ring
    rw [hsum] at h6
    have hlhs : 46656 * (5 * a1 * (5 * a2) * (5 * a3) * (5 * a4) * (5 * a5) * S) =
        (46656 * S) * (3125 * (a1 * a2 * a3 * a4 * a5)) := by ring
    have hrhs : (6 * S) ^ 6 = (46656 * S) * S ^ 5 := by ring
    rw [hlhs, hrhs] at h6
    exact Nat.le_of_mul_le_mul_left h6 (by positivity)

private lemma step_succ (x p e : ℕ) : x * p + (x * e + p) ≤ (x + 1) * (p + e) := by
  nlinarith

private lemma prod_succ_ge_5 (q1 q2 q3 q4 q5 : ℕ) :
    q1 * q2 * q3 * q4 * q5 +
      (q2 * q3 * q4 * q5 + q1 * q3 * q4 * q5 + q1 * q2 * q4 * q5 +
        q1 * q2 * q3 * q5 + q1 * q2 * q3 * q4) ≤
      (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) := by
  have h2 : q4 * q5 + (q4 * 1 + q5) ≤ (q4 + 1) * (q5 + 1) := step_succ q4 q5 1
  have h3 : q3 * (q4 * q5) + (q3 * (q4 * 1 + q5) + q4 * q5) ≤
      (q3 + 1) * ((q4 + 1) * (q5 + 1)) :=
    (step_succ q3 (q4 * q5) (q4 * 1 + q5)).trans (Nat.mul_le_mul_left _ h2)
  have h4 : q2 * (q3 * (q4 * q5)) + (q2 * (q3 * (q4 * 1 + q5) + q4 * q5) + q3 * (q4 * q5)) ≤
      (q2 + 1) * ((q3 + 1) * ((q4 + 1) * (q5 + 1))) :=
    (step_succ q2 _ _).trans (Nat.mul_le_mul_left _ h3)
  have h5 : q1 * (q2 * (q3 * (q4 * q5))) +
      (q1 * (q2 * (q3 * (q4 * 1 + q5) + q4 * q5) + q3 * (q4 * q5)) + q2 * (q3 * (q4 * q5))) ≤
      (q1 + 1) * ((q2 + 1) * ((q3 + 1) * ((q4 + 1) * (q5 + 1)))) :=
    (step_succ q1 _ _).trans (Nat.mul_le_mul_left _ h4)
  have hl : q1 * (q2 * (q3 * (q4 * q5))) +
      (q1 * (q2 * (q3 * (q4 * 1 + q5) + q4 * q5) + q3 * (q4 * q5)) + q2 * (q3 * (q4 * q5))) =
      q1 * q2 * q3 * q4 * q5 +
        (q2 * q3 * q4 * q5 + q1 * q3 * q4 * q5 + q1 * q2 * q4 * q5 +
          q1 * q2 * q3 * q5 + q1 * q2 * q3 * q4) := by ring
  have hr : (q1 + 1) * ((q2 + 1) * ((q3 + 1) * ((q4 + 1) * (q5 + 1)))) =
      (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) := by ring
  rwa [hl, hr] at h5

private lemma prod_succ_ge_6 (q1 q2 q3 q4 q5 q6 : ℕ) :
    q1 * q2 * q3 * q4 * q5 * q6 +
      (q2 * q3 * q4 * q5 * q6 + q1 * q3 * q4 * q5 * q6 + q1 * q2 * q4 * q5 * q6 +
        q1 * q2 * q3 * q5 * q6 + q1 * q2 * q3 * q4 * q6 + q1 * q2 * q3 * q4 * q5) ≤
      (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) * (q6 + 1) := by
  have h5 := prod_succ_ge_5 q2 q3 q4 q5 q6
  have h6 : q1 * (q2 * q3 * q4 * q5 * q6) +
      (q1 * (q3 * q4 * q5 * q6 + q2 * q4 * q5 * q6 + q2 * q3 * q5 * q6 +
        q2 * q3 * q4 * q6 + q2 * q3 * q4 * q5) + q2 * q3 * q4 * q5 * q6) ≤
      (q1 + 1) * ((q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) * (q6 + 1)) :=
    (step_succ q1 _ _).trans (Nat.mul_le_mul_left _ h5)
  have hl : q1 * (q2 * q3 * q4 * q5 * q6) +
      (q1 * (q3 * q4 * q5 * q6 + q2 * q4 * q5 * q6 + q2 * q3 * q5 * q6 +
        q2 * q3 * q4 * q6 + q2 * q3 * q4 * q5) + q2 * q3 * q4 * q5 * q6) =
      q1 * q2 * q3 * q4 * q5 * q6 +
        (q2 * q3 * q4 * q5 * q6 + q1 * q3 * q4 * q5 * q6 + q1 * q2 * q4 * q5 * q6 +
          q1 * q2 * q3 * q5 * q6 + q1 * q2 * q3 * q4 * q6 + q1 * q2 * q3 * q4 * q5) := by ring
  have hr : (q1 + 1) * ((q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) * (q6 + 1)) =
      (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) * (q6 + 1) := by ring
  rwa [hl, hr] at h6

private lemma contra_6 {M S_M B q1 q2 q3 q4 q5 q6 q7 : ℕ}
    (hM : 0 < M) (hB : 0 < B)
    (hMB : 10 ^ 21 ≤ M * B ^ 7)
    (hSM : 2 * B * M ≤ (B + 6) * S_M)
    (hq1 : 0 < q1) (h12 : q1 ≤ q2) (h23 : q2 ≤ q3) (h34 : q3 ≤ q4)
    (h45 : q4 ≤ q5) (h56 : q5 ≤ q6) (h67 : q6 ≤ q7)
    (hbound : M * (q1 * q2 * q3 * q4 * q5 * q6 * q7) < 10 ^ 21)
    (hdef : S_M * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) * (q6 + 1)) <
      2 * (M * (q1 * q2 * q3 * q4 * q5 * q6))) : False := by
  let P := q1 * q2 * q3 * q4 * q5 * q6
  have hPpos : 0 < P := by
    dsimp only [P]
    have : 0 < q2 := by omega
    have : 0 < q3 := by omega
    have : 0 < q4 := by omega
    have : 0 < q5 := by omega
    have : 0 < q6 := by omega
    positivity
  have hPq7 : P * q7 < B ^ 7 :=
    Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hbound hMB)
  have hPleq7 : P ≤ q7 ^ 6 := by
    have h1 : q1 ≤ q7 := by omega
    have h2 : q2 ≤ q7 := by omega
    have h3 : q3 ≤ q7 := by omega
    have h4 : q4 ≤ q7 := by omega
    have h5 : q5 ≤ q7 := by omega
    have h6 : q6 ≤ q7 := by omega
    calc P = q1 * q2 * q3 * q4 * q5 * q6 := rfl
      _ ≤ q7 * q7 * q7 * q7 * q7 * q7 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6
      _ = q7 ^ 6 := by ring
  have hP7 : P ^ 7 < (B ^ 6) ^ 7 := by
    calc P ^ 7 = P ^ 6 * P := by ring
      _ ≤ P ^ 6 * q7 ^ 6 := Nat.mul_le_mul_left _ hPleq7
      _ = (P * q7) ^ 6 := by ring
      _ < (B ^ 7) ^ 6 := Nat.pow_lt_pow_left hPq7 (by decide)
      _ = (B ^ 6) ^ 7 := by ring
  have hPB : P < B ^ 6 := lt_of_pow_lt_pow_left₀ 7 (Nat.zero_le _) hP7
  let t1 := q2 * q3 * q4 * q5 * q6
  let t2 := q1 * q3 * q4 * q5 * q6
  let t3 := q1 * q2 * q4 * q5 * q6
  let t4 := q1 * q2 * q3 * q5 * q6
  let t5 := q1 * q2 * q3 * q4 * q6
  let t6 := q1 * q2 * q3 * q4 * q5
  let E := t1 + t2 + t3 + t4 + t5 + t6
  have htprod : t1 * t2 * t3 * t4 * t5 * t6 = P ^ 5 := by
    dsimp only [t1, t2, t3, t4, t5, t6, P]; ring
  have ham := amgm6 t1 t2 t3 t4 t5 t6
  rw [htprod] at ham
  have h6P : (6 * P) ^ 6 < (B * E) ^ 6 := by
    calc (6 * P) ^ 6 = 46656 * P ^ 5 * P := by ring
      _ < 46656 * P ^ 5 * B ^ 6 := Nat.mul_lt_mul_of_pos_left hPB (by positivity)
      _ ≤ E ^ 6 * B ^ 6 := Nat.mul_le_mul_right _ ham
      _ = (B * E) ^ 6 := by ring
  have hBE : 6 * P < B * E := lt_of_pow_lt_pow_left₀ 6 (Nat.zero_le _) h6P
  have hprod_ge : P + E ≤ (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) * (q6 + 1) :=
    prod_succ_ge_6 q1 q2 q3 q4 q5 q6
  have hBP : (B + 6) * P <
      B * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) * (q6 + 1)) := by
    calc (B + 6) * P = B * P + 6 * P := by ring
      _ < B * P + B * E := Nat.add_lt_add_left hBE _
      _ = B * (P + E) := by ring
      _ ≤ B * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) * (q6 + 1)) :=
          Nat.mul_le_mul_left B hprod_ge
  have hSMpos : 0 < S_M := by
    by_contra h0
    have hSM0 : S_M = 0 := by omega
    rw [hSM0, mul_zero] at hSM
    have : 0 < 2 * B * M := by positivity
    omega
  have hfin : B * (2 * (M * P)) <
      B * (S_M * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) * (q6 + 1))) := by
    calc B * (2 * (M * P)) = (2 * B * M) * P := by ring
      _ ≤ (B + 6) * S_M * P := Nat.mul_le_mul_right P hSM
      _ = S_M * ((B + 6) * P) := by ring
      _ < S_M * (B * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) * (q6 + 1))) :=
          Nat.mul_lt_mul_of_pos_left hBP hSMpos
      _ = B * (S_M * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) * (q6 + 1))) := by ring
  have hlt := Nat.lt_of_mul_lt_mul_left hfin
  dsimp only [P] at hlt
  omega

private lemma contra_5 {M S_M B q1 q2 q3 q4 q5 q6 : ℕ}
    (hM : 0 < M) (hB : 0 < B)
    (hMB : 10 ^ 21 ≤ M * B ^ 6)
    (hSM : 2 * B * M ≤ (B + 5) * S_M)
    (hq1 : 0 < q1) (h12 : q1 ≤ q2) (h23 : q2 ≤ q3) (h34 : q3 ≤ q4)
    (h45 : q4 ≤ q5) (h56 : q5 ≤ q6)
    (hbound : M * (q1 * q2 * q3 * q4 * q5 * q6) < 10 ^ 21)
    (hdef : S_M * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1)) <
      2 * (M * (q1 * q2 * q3 * q4 * q5))) : False := by
  let P := q1 * q2 * q3 * q4 * q5
  have hPpos : 0 < P := by
    dsimp only [P]
    have : 0 < q2 := by omega
    have : 0 < q3 := by omega
    have : 0 < q4 := by omega
    have : 0 < q5 := by omega
    positivity
  have hPq6 : P * q6 < B ^ 6 :=
    Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hbound hMB)
  have hPleq6 : P ≤ q6 ^ 5 := by
    have h1 : q1 ≤ q6 := by omega
    have h2 : q2 ≤ q6 := by omega
    have h3 : q3 ≤ q6 := by omega
    have h4 : q4 ≤ q6 := by omega
    have h5 : q5 ≤ q6 := by omega
    calc P = q1 * q2 * q3 * q4 * q5 := rfl
      _ ≤ q6 * q6 * q6 * q6 * q6 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5
      _ = q6 ^ 5 := by ring
  have hP6 : P ^ 6 < (B ^ 5) ^ 6 := by
    calc P ^ 6 = P ^ 5 * P := by ring
      _ ≤ P ^ 5 * q6 ^ 5 := Nat.mul_le_mul_left _ hPleq6
      _ = (P * q6) ^ 5 := by ring
      _ < (B ^ 6) ^ 5 := Nat.pow_lt_pow_left hPq6 (by decide)
      _ = (B ^ 5) ^ 6 := by ring
  have hPB : P < B ^ 5 := lt_of_pow_lt_pow_left₀ 6 (Nat.zero_le _) hP6
  let t1 := q2 * q3 * q4 * q5
  let t2 := q1 * q3 * q4 * q5
  let t3 := q1 * q2 * q4 * q5
  let t4 := q1 * q2 * q3 * q5
  let t5 := q1 * q2 * q3 * q4
  let E := t1 + t2 + t3 + t4 + t5
  have htprod : t1 * t2 * t3 * t4 * t5 = P ^ 4 := by
    dsimp only [t1, t2, t3, t4, t5, P]; ring
  have ham := amgm5 t1 t2 t3 t4 t5
  rw [htprod] at ham
  have h5P : (5 * P) ^ 5 < (B * E) ^ 5 := by
    calc (5 * P) ^ 5 = 3125 * P ^ 4 * P := by ring
      _ < 3125 * P ^ 4 * B ^ 5 := Nat.mul_lt_mul_of_pos_left hPB (by positivity)
      _ ≤ E ^ 5 * B ^ 5 := Nat.mul_le_mul_right _ ham
      _ = (B * E) ^ 5 := by ring
  have hBE : 5 * P < B * E := lt_of_pow_lt_pow_left₀ 5 (Nat.zero_le _) h5P
  have hprod_ge : P + E ≤ (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) :=
    prod_succ_ge_5 q1 q2 q3 q4 q5
  have hBP : (B + 5) * P <
      B * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1)) := by
    calc (B + 5) * P = B * P + 5 * P := by ring
      _ < B * P + B * E := Nat.add_lt_add_left hBE _
      _ = B * (P + E) := by ring
      _ ≤ B * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1)) :=
          Nat.mul_le_mul_left B hprod_ge
  have hSMpos : 0 < S_M := by
    by_contra h0
    have hSM0 : S_M = 0 := by omega
    rw [hSM0, mul_zero] at hSM
    have : 0 < 2 * B * M := by positivity
    omega
  have hfin : B * (2 * (M * P)) <
      B * (S_M * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1))) := by
    calc B * (2 * (M * P)) = (2 * B * M) * P := by ring
      _ ≤ (B + 5) * S_M * P := Nat.mul_le_mul_right P hSM
      _ = S_M * ((B + 5) * P) := by ring
      _ < S_M * (B * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1))) :=
          Nat.mul_lt_mul_of_pos_left hBP hSMpos
      _ = B * (S_M * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1))) := by ring
  have hlt := Nat.lt_of_mul_lt_mul_left hfin
  dsimp only [P] at hlt
  omega

private lemma sigma_one_lt_two_mul_of_deficient {d : ℕ} (hd : d.Deficient) :
    ArithmeticFunction.sigma 1 d < 2 * d := by
  have hpos : 0 < d := hd.pos
  have hsum : ArithmeticFunction.sigma 1 d = (∑ i ∈ d.properDivisors, i) + d := by
    rw [ArithmeticFunction.sigma_one_apply, ← Nat.insert_self_properDivisors hpos.ne',
      Finset.sum_insert Nat.self_notMem_properDivisors, add_comm]
  have hlt : ∑ i ∈ d.properDivisors, i < d := hd
  omega

private lemma mem_properDivisors_of_mul_dvd {d r n : ℕ} (hd : 0 < d) (hr : 1 < r)
    (hn : 0 < n) (hdvd : d * r ∣ n) : d ∈ n.properDivisors := by
  rw [Nat.mem_properDivisors]
  refine ⟨dvd_trans (dvd_mul_right d r) hdvd, ?_⟩
  have hle : d * r ≤ n := Nat.le_of_dvd hn hdvd
  have hlt : d < d * r := lt_mul_of_one_lt_right hd hr
  omega

private lemma coprime_of_lt_prime {a p : ℕ} (ha : 0 < a) (hap : a < p) (hp : p.Prime) :
    Nat.Coprime a p :=
  Nat.coprime_comm.mpr (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha hap))

private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction.sigma 1 p = p + 1 := by
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (p := p) (i := 1) hp
  simp only [pow_one, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero] at h
  omega

private lemma sigma_one_mul_prime {a p : ℕ} (hp : p.Prime) (hcop : Nat.Coprime a p) :
    ArithmeticFunction.sigma 1 (a * p) = ArithmeticFunction.sigma 1 a * (p + 1) := by
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_one_prime hp]

private lemma sigma_M1 : ArithmeticFunction.sigma 1 37238955 = 70792848 := by
  have hM : (37238955 : ℕ) = 3 * 5 * 13 * 19 ^ 2 * 23 ^ 2 := by norm_num
  rw [hM,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    sigma_one_prime (by decide), sigma_one_prime (by decide), sigma_one_prime (by decide),
    ArithmeticFunction.sigma_one_apply_prime_pow (by decide),
    ArithmeticFunction.sigma_one_apply_prime_pow (by decide)]
  norm_num [Finset.sum_range_succ]

private lemma sigma_M2 : ArithmeticFunction.sigma 1 46953465 = 92171520 := by
  have hM : (46953465 : ℕ) = 3 * 5 * 13 * 19 ^ 2 * 23 * 29 := by norm_num
  rw [hM,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    sigma_one_prime (by decide), sigma_one_prime (by decide), sigma_one_prime (by decide),
    ArithmeticFunction.sigma_one_apply_prime_pow (by decide),
    sigma_one_prime (by decide), sigma_one_prime (by decide)]
  norm_num [Finset.sum_range_succ]

private lemma sigma_M3 : ArithmeticFunction.sigma 1 50191635 = 98316288 := by
  have hM : (50191635 : ℕ) = 3 * 5 * 13 * 19 ^ 2 * 23 * 31 := by norm_num
  rw [hM,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    sigma_one_prime (by decide), sigma_one_prime (by decide), sigma_one_prime (by decide),
    ArithmeticFunction.sigma_one_apply_prime_pow (by decide),
    sigma_one_prime (by decide), sigma_one_prime (by decide)]
  norm_num [Finset.sum_range_succ]

private lemma coprime_M1 {q : ℕ} (hq : q.Prime) (hgt : 23 < q) : Nat.Coprime 37238955 q := by
  have hM : (37238955 : ℕ) = 3 * 5 * 13 * 19 ^ 2 * 23 ^ 2 := by norm_num
  rw [hM]
  exact (((((coprime_of_lt_prime (by decide) (by omega) hq).mul_left
    (coprime_of_lt_prime (by decide) (by omega) hq)).mul_left
    (coprime_of_lt_prime (by decide) (by omega) hq)).mul_left
    ((coprime_of_lt_prime (by decide) (by omega) hq).pow_left 2)).mul_left
    ((coprime_of_lt_prime (by decide) (by omega) hq).pow_left 2))

private lemma coprime_M2 {q : ℕ} (hq : q.Prime) (hgt : 29 < q) : Nat.Coprime 46953465 q := by
  have hM : (46953465 : ℕ) = 3 * 5 * 13 * 19 ^ 2 * 23 * 29 := by norm_num
  rw [hM]
  exact ((((((coprime_of_lt_prime (by decide) (by omega) hq).mul_left
    (coprime_of_lt_prime (by decide) (by omega) hq)).mul_left
    (coprime_of_lt_prime (by decide) (by omega) hq)).mul_left
    ((coprime_of_lt_prime (by decide) (by omega) hq).pow_left 2)).mul_left
    (coprime_of_lt_prime (by decide) (by omega) hq)).mul_left
    (coprime_of_lt_prime (by decide) (by omega) hq))

private lemma coprime_M3 {q : ℕ} (hq : q.Prime) (hgt : 31 < q) : Nat.Coprime 50191635 q := by
  have hM : (50191635 : ℕ) = 3 * 5 * 13 * 19 ^ 2 * 23 * 31 := by norm_num
  rw [hM]
  exact ((((((coprime_of_lt_prime (by decide) (by omega) hq).mul_left
    (coprime_of_lt_prime (by decide) (by omega) hq)).mul_left
    (coprime_of_lt_prime (by decide) (by omega) hq)).mul_left
    ((coprime_of_lt_prime (by decide) (by omega) hq).pow_left 2)).mul_left
    (coprime_of_lt_prime (by decide) (by omega) hq)).mul_left
    (coprime_of_lt_prime (by decide) (by omega) hq))

private lemma sigma_mul_6 {M q1 q2 q3 q4 q5 q6 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq4 : q4.Prime) (hq5 : q5.Prime) (hq6 : q6.Prime)
    (h12 : q1 < q2) (h23 : q2 < q3) (h34 : q3 < q4) (h45 : q4 < q5) (h56 : q5 < q6)
    (hc1 : Nat.Coprime M q1) (hc2 : Nat.Coprime M q2) (hc3 : Nat.Coprime M q3)
    (hc4 : Nat.Coprime M q4) (hc5 : Nat.Coprime M q5) (hc6 : Nat.Coprime M q6) :
    ArithmeticFunction.sigma 1 (M * (q1 * q2 * q3 * q4 * q5 * q6)) =
      ArithmeticFunction.sigma 1 M *
        ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) * (q6 + 1)) := by
  have hassoc : M * (q1 * q2 * q3 * q4 * q5 * q6) = M * q1 * q2 * q3 * q4 * q5 * q6 := by ring
  rw [hassoc]
  have hcop2 : Nat.Coprime (M * q1) q2 :=
    hc2.mul_left (coprime_of_lt_prime hq1.pos h12 hq2)
  have hcop3 : Nat.Coprime (M * q1 * q2) q3 :=
    (hc3.mul_left (coprime_of_lt_prime hq1.pos (by omega) hq3)).mul_left
      (coprime_of_lt_prime hq2.pos h23 hq3)
  have hcop4 : Nat.Coprime (M * q1 * q2 * q3) q4 :=
    ((hc4.mul_left (coprime_of_lt_prime hq1.pos (by omega) hq4)).mul_left
      (coprime_of_lt_prime hq2.pos (by omega) hq4)).mul_left
      (coprime_of_lt_prime hq3.pos h34 hq4)
  have hcop5 : Nat.Coprime (M * q1 * q2 * q3 * q4) q5 :=
    (((hc5.mul_left (coprime_of_lt_prime hq1.pos (by omega) hq5)).mul_left
      (coprime_of_lt_prime hq2.pos (by omega) hq5)).mul_left
      (coprime_of_lt_prime hq3.pos (by omega) hq5)).mul_left
      (coprime_of_lt_prime hq4.pos h45 hq5)
  have hcop6 : Nat.Coprime (M * q1 * q2 * q3 * q4 * q5) q6 :=
    ((((hc6.mul_left (coprime_of_lt_prime hq1.pos (by omega) hq6)).mul_left
      (coprime_of_lt_prime hq2.pos (by omega) hq6)).mul_left
      (coprime_of_lt_prime hq3.pos (by omega) hq6)).mul_left
      (coprime_of_lt_prime hq4.pos (by omega) hq6)).mul_left
      (coprime_of_lt_prime hq5.pos h56 hq6)
  rw [sigma_one_mul_prime hq6 hcop6, sigma_one_mul_prime hq5 hcop5,
    sigma_one_mul_prime hq4 hcop4, sigma_one_mul_prime hq3 hcop3,
    sigma_one_mul_prime hq2 hcop2, sigma_one_mul_prime hq1 hc1]
  ring

private lemma sigma_mul_5 {M q1 q2 q3 q4 q5 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq4 : q4.Prime) (hq5 : q5.Prime)
    (h12 : q1 < q2) (h23 : q2 < q3) (h34 : q3 < q4) (h45 : q4 < q5)
    (hc1 : Nat.Coprime M q1) (hc2 : Nat.Coprime M q2) (hc3 : Nat.Coprime M q3)
    (hc4 : Nat.Coprime M q4) (hc5 : Nat.Coprime M q5) :
    ArithmeticFunction.sigma 1 (M * (q1 * q2 * q3 * q4 * q5)) =
      ArithmeticFunction.sigma 1 M *
        ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1)) := by
  have hassoc : M * (q1 * q2 * q3 * q4 * q5) = M * q1 * q2 * q3 * q4 * q5 := by ring
  rw [hassoc]
  have hcop2 : Nat.Coprime (M * q1) q2 :=
    hc2.mul_left (coprime_of_lt_prime hq1.pos h12 hq2)
  have hcop3 : Nat.Coprime (M * q1 * q2) q3 :=
    (hc3.mul_left (coprime_of_lt_prime hq1.pos (by omega) hq3)).mul_left
      (coprime_of_lt_prime hq2.pos h23 hq3)
  have hcop4 : Nat.Coprime (M * q1 * q2 * q3) q4 :=
    ((hc4.mul_left (coprime_of_lt_prime hq1.pos (by omega) hq4)).mul_left
      (coprime_of_lt_prime hq2.pos (by omega) hq4)).mul_left
      (coprime_of_lt_prime hq3.pos h34 hq4)
  have hcop5 : Nat.Coprime (M * q1 * q2 * q3 * q4) q5 :=
    (((hc5.mul_left (coprime_of_lt_prime hq1.pos (by omega) hq5)).mul_left
      (coprime_of_lt_prime hq2.pos (by omega) hq5)).mul_left
      (coprime_of_lt_prime hq3.pos (by omega) hq5)).mul_left
      (coprime_of_lt_prime hq4.pos h45 hq5)
  rw [sigma_one_mul_prime hq5 hcop5, sigma_one_mul_prime hq4 hcop4,
    sigma_one_mul_prime hq3 hcop3, sigma_one_mul_prime hq2 hcop2,
    sigma_one_mul_prime hq1 hc1]
  ring

private lemma odd_prime_in_25_32 {p : ℕ} (hp : p.Prime) (hlo : 25 ≤ p) (hhi : p < 33) :
    p = 29 ∨ p = 31 := by
  interval_cases p <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hp (by decide)

end OMA.P_Erdos470_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1

open OMA.P_Erdos470_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro hclosed xs ys hfit hpp
  dsimp only
  intro hnlt hweird hdef
  rcases hfit with ⟨hxs, hys, hylen⟩
  rcases xs with _ | ⟨⟨x1p, e1⟩, xs⟩; · cases hxs
  cases hxs with | cons hx1 hxs =>
  rcases xs with _ | ⟨⟨x2p, e2⟩, xs⟩; · cases hxs
  cases hxs with | cons hx2 hxs =>
  rcases xs with _ | ⟨⟨x3p, e3⟩, xs⟩; · cases hxs
  cases hxs with | cons hx3 hxs =>
  rcases xs with _ | ⟨⟨x4p, e4⟩, xs⟩; · cases hxs
  cases hxs with | cons hx4 hxs =>
  rcases xs with _ | ⟨⟨x5p, e5⟩, xs⟩; · cases hxs
  cases hxs with | cons hx5 hxs =>
  rcases xs with _ | ⟨_, _⟩; swap; · cases hxs
  rcases hx1 with ⟨_, h1p, _, h1e⟩
  rcases hx2 with ⟨_, h2p, _, h2e⟩
  rcases hx3 with ⟨_, h3p, _, h3e⟩
  rcases hx4 with ⟨_, h4p, _, h4e⟩
  rcases hx5 with ⟨_, h5p, he5, _⟩
  dsimp only at h1p h1e h2p h2e h3p h3e h4p h4e h5p he5
  have hx1p : x1p = 3 := h1p.symm
  have hx2p : x2p = 5 := h2p.symm
  have hx3p : x3p = 13 := h3p.symm
  have hx4p : x4p = 19 := h4p.symm
  have hx5p : x5p = 23 := h5p.symm
  have he1 : e1 = 1 := (h1e rfl).symm
  have he2 : e2 = 1 := (h2e rfl).symm
  have he3 : e3 = 1 := (h3e rfl).symm
  have he4 : e4 = 2 := (h4e rfl).symm
  subst hx1p; subst hx2p; subst hx3p; subst hx4p; subst hx5p
  subst he1; subst he2; subst he3; subst he4
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | ⟨⟨p4, a4⟩,
    _ | ⟨⟨p5, a5⟩, _ | ⟨⟨p6, a6⟩, _ | ⟨⟨p7, a7⟩, _ | _⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp only [List.length_nil, List.length_cons] at hylen; omega)
  simp only [List.foldr_cons, List.foldr_nil] at hys
  rcases hys with ⟨hp1_ge, hp1_gt, hp1_p, hp1_odd, ha1, hys_rest⟩
  by_cases hbase : e5 = 1 ∧ 33 ≤ p1
  · refine hclosed [(3, 1), (5, 1), (13, 1), (19, 2), (23, e5)]
      [(p1, a1), (p2, a2), (p3, a3), (p4, a4), (p5, a5), (p6, a6), (p7, a7)]
      ⟨?_, ?_, rfl⟩ hpp hnlt hweird hdef
    · refine List.Forall₂.cons ⟨(by decide : Nat.Prime 3), rfl, le_rfl, fun _ => rfl⟩
        (List.Forall₂.cons ⟨(by decide : Nat.Prime 5), rfl, le_rfl, fun _ => rfl⟩
        (List.Forall₂.cons ⟨(by decide : Nat.Prime 13), rfl, le_rfl, fun _ => rfl⟩
        (List.Forall₂.cons ⟨(by decide : Nat.Prime 19), rfl, le_rfl, fun _ => rfl⟩
        (List.Forall₂.cons ⟨(by decide : Nat.Prime 23), rfl, he5, fun _ => hbase.1.symm⟩ List.Forall₂.nil))))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨hbase.2, hp1_gt, hp1_p, hp1_odd, ha1, hys_rest⟩
  · rcases hys_rest with ⟨hp2_ge, _, hp2_p, _, ha2,
      hp3_ge, _, hp3_p, _, ha3,
      hp4_ge, _, hp4_p, _, ha4,
      hp5_ge, _, hp5_p, _, ha5,
      hp6_ge, _, hp6_p, _, ha6,
      hp7_ge, _, hp7_p, _, ha7, _⟩
    set n := (([(3, 1), (5, 1), (13, 1), (19, 2), (23, e5)] ++
      [(p1, a1), (p2, a2), (p3, a3), (p4, a4), (p5, a5), (p6, a6), (p7, a7)]).map
      fun x : ℕ × ℕ => x.1 ^ x.2).prod
    have hn_pos : 0 < n := hweird.pos
    have hn_eq : n = 3 * 5 * 13 * 19 ^ 2 * 23 ^ e5 *
        (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6 * p7 ^ a7) := by
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, pow_one]
      ring
    have hdvd_p1 : p1 ∣ p1 ^ a1 := dvd_pow_self p1 (by omega)
    have hdvd_p2 : p2 ∣ p2 ^ a2 := dvd_pow_self p2 (by omega)
    have hdvd_p3 : p3 ∣ p3 ^ a3 := dvd_pow_self p3 (by omega)
    have hdvd_p4 : p4 ∣ p4 ^ a4 := dvd_pow_self p4 (by omega)
    have hdvd_p5 : p5 ∣ p5 ^ a5 := dvd_pow_self p5 (by omega)
    have hdvd_p6 : p6 ∣ p6 ^ a6 := dvd_pow_self p6 (by omega)
    have hdvd_p7 : p7 ∣ p7 ^ a7 := dvd_pow_self p7 (by omega)
    by_cases he5_ge2 : 2 ≤ e5
    · let M : ℕ := 37238955
      let d : ℕ := M * (p1 * p2 * p3 * p4 * p5 * p6)
      have h23dvd : 23 ^ 2 ∣ 23 ^ e5 := Nat.pow_dvd_pow 23 he5_ge2
      have hMdvd : M ∣ 3 * 5 * 13 * 19 ^ 2 * 23 ^ e5 := by
        have hMdef : M = 3 * 5 * 13 * 19 ^ 2 * 23 ^ 2 := by norm_num [M]
        rw [hMdef]
        exact mul_dvd_mul_left _ h23dvd
      have hQ_dvd : (p1 * p2 * p3 * p4 * p5 * p6) * p7 ∣
          p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6 * p7 ^ a7 :=
        mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
          (mul_dvd_mul hdvd_p1 hdvd_p2) hdvd_p3) hdvd_p4) hdvd_p5) hdvd_p6) hdvd_p7
      have hd_mul_dvd : d * p7 ∣ n := by
        rw [hn_eq]
        have hassoc : d * p7 = M * ((p1 * p2 * p3 * p4 * p5 * p6) * p7) := by
          dsimp only [d]; ring
        rw [hassoc]
        exact mul_dvd_mul hMdvd hQ_dvd
      have hd_pos : 0 < d := by
        dsimp only [d, M]
        have := hp1_p.pos; have := hp2_p.pos; have := hp3_p.pos
        have := hp4_p.pos; have := hp5_p.pos; have := hp6_p.pos
        positivity
      have hd_mem : d ∈ n.properDivisors :=
        mem_properDivisors_of_mul_dvd hd_pos hp7_p.one_lt hn_pos hd_mul_dvd
      have hsig_lt : ArithmeticFunction.sigma 1 d < 2 * d :=
        sigma_one_lt_two_mul_of_deficient (hdef d hd_mem)
      have hsig_eq : ArithmeticFunction.sigma 1 d =
          70792848 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by
        dsimp only [d, M]
        rw [sigma_mul_6 hp1_p hp2_p hp3_p hp4_p hp5_p hp6_p
          (by omega) (by omega) (by omega) (by omega) (by omega)
          (coprime_M1 hp1_p (by omega)) (coprime_M1 hp2_p (by omega))
          (coprime_M1 hp3_p (by omega)) (coprime_M1 hp4_p (by omega))
          (coprime_M1 hp5_p (by omega)) (coprime_M1 hp6_p (by omega)), sigma_M1]
      have hbound : M * (p1 * p2 * p3 * p4 * p5 * p6 * p7) < 10 ^ 21 := by
        have hle : d * p7 ≤ n := Nat.le_of_dvd hn_pos hd_mul_dvd
        have heq : M * (p1 * p2 * p3 * p4 * p5 * p6 * p7) = d * p7 := by dsimp only [d]; ring
        omega
      rw [hsig_eq] at hsig_lt
      exact contra_6 (M := 37238955) (S_M := 70792848) (B := 84)
        (by decide) (by decide) (by decide) (by decide)
        hp1_p.pos (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        hbound hsig_lt
    · have he5_eq1 : e5 = 1 := by omega
      have hp1_lt33 : p1 < 33 := by omega
      have hp1_cases : p1 = 29 ∨ p1 = 31 := odd_prime_in_25_32 hp1_p hp1_ge hp1_lt33
      rcases hp1_cases with rfl | rfl
      · let M : ℕ := 46953465
        let d : ℕ := M * (p2 * p3 * p4 * p5 * p6)
        have hMdvd : M ∣ 3 * 5 * 13 * 19 ^ 2 * 23 ^ e5 * 29 ^ a1 := by
          have hMdef : M = 3 * 5 * 13 * 19 ^ 2 * 23 ^ 1 * 29 := by norm_num [M]
          rw [hMdef, he5_eq1]
          exact mul_dvd_mul_left _ hdvd_p1
        have hQ_dvd : (p2 * p3 * p4 * p5 * p6) * p7 ∣
            p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6 * p7 ^ a7 :=
          mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
            (mul_dvd_mul hdvd_p2 hdvd_p3) hdvd_p4) hdvd_p5) hdvd_p6) hdvd_p7
        have hd_mul_dvd : d * p7 ∣ n := by
          rw [hn_eq]
          have hrearr : 3 * 5 * 13 * 19 ^ 2 * 23 ^ e5 *
              (29 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6 * p7 ^ a7) =
              (3 * 5 * 13 * 19 ^ 2 * 23 ^ e5 * 29 ^ a1) *
              (p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6 * p7 ^ a7) := by ring
          have hassoc : d * p7 = M * ((p2 * p3 * p4 * p5 * p6) * p7) := by
            dsimp only [d]; ring
          rw [hrearr, hassoc]
          exact mul_dvd_mul hMdvd hQ_dvd
        have hd_pos : 0 < d := by
          dsimp only [d, M]
          have := hp2_p.pos; have := hp3_p.pos; have := hp4_p.pos
          have := hp5_p.pos; have := hp6_p.pos
          positivity
        have hd_mem : d ∈ n.properDivisors :=
          mem_properDivisors_of_mul_dvd hd_pos hp7_p.one_lt hn_pos hd_mul_dvd
        have hsig_lt : ArithmeticFunction.sigma 1 d < 2 * d :=
          sigma_one_lt_two_mul_of_deficient (hdef d hd_mem)
        have hsig_eq : ArithmeticFunction.sigma 1 d =
            92171520 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by
          dsimp only [d, M]
          rw [sigma_mul_5 hp2_p hp3_p hp4_p hp5_p hp6_p
            (by omega) (by omega) (by omega) (by omega)
            (coprime_M2 hp2_p (by omega)) (coprime_M2 hp3_p (by omega))
            (coprime_M2 hp4_p (by omega)) (coprime_M2 hp5_p (by omega))
            (coprime_M2 hp6_p (by omega)), sigma_M2]
        have hbound : M * (p2 * p3 * p4 * p5 * p6 * p7) < 10 ^ 21 := by
          have hle : d * p7 ≤ n := Nat.le_of_dvd hn_pos hd_mul_dvd
          have heq : M * (p2 * p3 * p4 * p5 * p6 * p7) = d * p7 := by dsimp only [d]; ring
          omega
        rw [hsig_eq] at hsig_lt
        exact contra_5 (M := 46953465) (S_M := 92171520) (B := 167)
          (by decide) (by decide) (by decide) (by decide)
          hp2_p.pos (by omega) (by omega) (by omega) (by omega) (by omega)
          hbound hsig_lt
      · let M : ℕ := 50191635
        let d : ℕ := M * (p2 * p3 * p4 * p5 * p6)
        have hMdvd : M ∣ 3 * 5 * 13 * 19 ^ 2 * 23 ^ e5 * 31 ^ a1 := by
          have hMdef : M = 3 * 5 * 13 * 19 ^ 2 * 23 ^ 1 * 31 := by norm_num [M]
          rw [hMdef, he5_eq1]
          exact mul_dvd_mul_left _ hdvd_p1
        have hQ_dvd : (p2 * p3 * p4 * p5 * p6) * p7 ∣
            p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6 * p7 ^ a7 :=
          mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
            (mul_dvd_mul hdvd_p2 hdvd_p3) hdvd_p4) hdvd_p5) hdvd_p6) hdvd_p7
        have hd_mul_dvd : d * p7 ∣ n := by
          rw [hn_eq]
          have hrearr : 3 * 5 * 13 * 19 ^ 2 * 23 ^ e5 *
              (31 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6 * p7 ^ a7) =
              (3 * 5 * 13 * 19 ^ 2 * 23 ^ e5 * 31 ^ a1) *
              (p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6 * p7 ^ a7) := by ring
          have hassoc : d * p7 = M * ((p2 * p3 * p4 * p5 * p6) * p7) := by
            dsimp only [d]; ring
          rw [hrearr, hassoc]
          exact mul_dvd_mul hMdvd hQ_dvd
        have hd_pos : 0 < d := by
          dsimp only [d, M]
          have := hp2_p.pos; have := hp3_p.pos; have := hp4_p.pos
          have := hp5_p.pos; have := hp6_p.pos
          positivity
        have hd_mem : d ∈ n.properDivisors :=
          mem_properDivisors_of_mul_dvd hd_pos hp7_p.one_lt hn_pos hd_mul_dvd
        have hsig_lt : ArithmeticFunction.sigma 1 d < 2 * d :=
          sigma_one_lt_two_mul_of_deficient (hdef d hd_mem)
        have hsig_eq : ArithmeticFunction.sigma 1 d =
            98316288 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by
          dsimp only [d, M]
          rw [sigma_mul_5 hp2_p hp3_p hp4_p hp5_p hp6_p
            (by omega) (by omega) (by omega) (by omega)
            (coprime_M3 hp2_p (by omega)) (coprime_M3 hp3_p (by omega))
            (coprime_M3 hp4_p (by omega)) (coprime_M3 hp5_p (by omega))
            (coprime_M3 hp6_p (by omega)), sigma_M3]
        have hbound : M * (p2 * p3 * p4 * p5 * p6 * p7) < 10 ^ 21 := by
          have hle : d * p7 ≤ n := Nat.le_of_dvd hn_pos hd_mul_dvd
          have heq : M * (p2 * p3 * p4 * p5 * p6 * p7) = d * p7 := by dsimp only [d]; ring
          omega
        rw [hsig_eq] at hsig_lt
        exact contra_5 (M := 50191635) (S_M := 98316288) (B := 165)
          (by decide) (by decide) (by decide) (by decide)
          hp2_p.pos (by omega) (by omega) (by omega) (by omega) (by omega)
          hbound hsig_lt
