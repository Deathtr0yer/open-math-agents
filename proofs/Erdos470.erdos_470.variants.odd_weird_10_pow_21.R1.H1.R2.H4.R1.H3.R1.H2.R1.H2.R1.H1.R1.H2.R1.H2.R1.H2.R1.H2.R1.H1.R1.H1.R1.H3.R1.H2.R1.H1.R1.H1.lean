import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1

/-!
# Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21...R1.H1.R1.H1`

We reduce the box with `41^e41` (`e41 >= 1`) and `43 <= p1 < ... < p6` to the two closed boxes
(`e41 = 1, 49 <= p1` and `e41 = 1, p1 = 47, a1 = 1, 87 <= p2`) via pure `ℕ` AM-GM abundancy
bounds on proper divisors (zero search tree). In the four remaining cases (`2 <= e41`,
`e41 = 1` with `p1 = 43`, `e41 = 1` with `p1 = 47` and `2 <= a1`, and `e41 = 1` with `p1 = 47`,
`a1 = 1`, `p2 < 87`), we exhibit an explicit proper divisor `d` of `n` (dropping `p6`) whose
abundancy exceeds `2` via 5-variable AM-GM, 4-variable AM-GM, or direct arithmetic, contradicting
`d.Deficient`.
-/

namespace OMA.P_Erdos470_Batch2_H1

private lemma amgm2 (a b : ℕ) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((a : ℤ) - b)]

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

private lemma amgm4 (a1 a2 a3 a4 : ℕ) :
    256 * (a1 * a2 * a3 * a4) ≤ (a1 + a2 + a3 + a4) ^ 4 := by
  let u := a1 + a2
  let v := a3 + a4
  have hu : 4 * (a1 * a2) ≤ u ^ 2 := amgm2 a1 a2
  have hv : 4 * (a3 * a4) ≤ v ^ 2 := amgm2 a3 a4
  have huv : 4 * (u * v) ≤ (u + v) ^ 2 := amgm2 u v
  have huvsq : (4 * (u * v)) ^ 2 ≤ ((u + v) ^ 2) ^ 2 := Nat.pow_le_pow_left huv 2
  have hprod : (4 * (a1 * a2)) * (4 * (a3 * a4)) ≤ u ^ 2 * v ^ 2 := Nat.mul_le_mul hu hv
  have hmul : 16 * ((4 * (a1 * a2)) * (4 * (a3 * a4))) ≤ 16 * (u ^ 2 * v ^ 2) :=
    Nat.mul_le_mul_left 16 hprod
  have hlhs : 16 * ((4 * (a1 * a2)) * (4 * (a3 * a4))) = 256 * (a1 * a2 * a3 * a4) := by ring
  have hmid : 16 * (u ^ 2 * v ^ 2) = (4 * (u * v)) ^ 2 := by ring
  have hrhs : ((u + v) ^ 2) ^ 2 = (a1 + a2 + a3 + a4) ^ 4 := by dsimp only [u, v]; ring
  rw [hlhs, hmid] at hmul
  rw [hrhs] at huvsq
  exact hmul.trans huvsq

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

private lemma prod_succ_ge_4 (q1 q2 q3 q4 : ℕ) :
    q1 * q2 * q3 * q4 +
      (q2 * q3 * q4 + q1 * q3 * q4 + q1 * q2 * q4 + q1 * q2 * q3) ≤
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
      q1 * q2 * q3 * q4 +
        (q2 * q3 * q4 + q1 * q3 * q4 + q1 * q2 * q4 + q1 * q2 * q3) := by ring
  have hr : (q1 + 1) * ((q2 + 1) * ((q3 + 1) * (q4 + 1))) =
      (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by ring
  rwa [hl, hr] at h4

private lemma prod_succ_ge_5 (q1 q2 q3 q4 q5 : ℕ) :
    q1 * q2 * q3 * q4 * q5 +
      (q2 * q3 * q4 * q5 + q1 * q3 * q4 * q5 + q1 * q2 * q4 * q5 +
        q1 * q2 * q3 * q5 + q1 * q2 * q3 * q4) ≤
      (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) := by
  have h4 := prod_succ_ge_4 q2 q3 q4 q5
  have h5 : q1 * (q2 * q3 * q4 * q5) +
      (q1 * (q3 * q4 * q5 + q2 * q4 * q5 + q2 * q3 * q5 + q2 * q3 * q4) +
        q2 * q3 * q4 * q5) ≤
      (q1 + 1) * ((q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1)) :=
    (step_succ q1 _ _).trans (Nat.mul_le_mul_left _ h4)
  have hl : q1 * (q2 * q3 * q4 * q5) +
      (q1 * (q3 * q4 * q5 + q2 * q4 * q5 + q2 * q3 * q5 + q2 * q3 * q4) +
        q2 * q3 * q4 * q5) =
      q1 * q2 * q3 * q4 * q5 +
        (q2 * q3 * q4 * q5 + q1 * q3 * q4 * q5 + q1 * q2 * q4 * q5 +
          q1 * q2 * q3 * q5 + q1 * q2 * q3 * q4) := by ring
  have hr : (q1 + 1) * ((q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1)) =
      (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) := by ring
  rwa [hl, hr] at h5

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

private lemma contra_4 {M S_M B q1 q2 q3 q4 q5 : ℕ}
    (hM : 0 < M) (hB : 0 < B)
    (hMB : 10 ^ 21 ≤ M * B ^ 5)
    (hSM : 2 * B * M ≤ (B + 4) * S_M)
    (hq1 : 0 < q1) (h12 : q1 ≤ q2) (h23 : q2 ≤ q3) (h34 : q3 ≤ q4) (h45 : q4 ≤ q5)
    (hbound : M * (q1 * q2 * q3 * q4 * q5) < 10 ^ 21)
    (hdef : S_M * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) <
      2 * (M * (q1 * q2 * q3 * q4))) : False := by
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
      _ ≤ q5 * q5 * q5 * q5 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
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
  have hBP : (B + 4) * P <
      B * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) := by
    calc (B + 4) * P = B * P + 4 * P := by ring
      _ < B * P + B * E := Nat.add_lt_add_left hBE _
      _ = B * (P + E) := by ring
      _ ≤ B * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) :=
          Nat.mul_le_mul_left B hprod_ge
  have hSMpos : 0 < S_M := by
    by_contra h0
    have hSM0 : S_M = 0 := by omega
    rw [hSM0, mul_zero] at hSM
    have : 0 < 2 * B * M := by positivity
    omega
  have hfin : B * (2 * (M * P)) <
      B * (S_M * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1))) := by
    calc B * (2 * (M * P)) = (2 * B * M) * P := by ring
      _ ≤ (B + 4) * S_M * P := Nat.mul_le_mul_right P hSM
      _ = S_M * ((B + 4) * P) := by ring
      _ < S_M * (B * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1))) :=
          Nat.mul_lt_mul_of_pos_left hBP hSMpos
      _ = B * (S_M * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1))) := by ring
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

private lemma sigma_M1 : ArithmeticFunction.sigma 1 143246415 = 277885440 := by
  have hM : (143246415 : ℕ) = 3 * 5 * 13 * 19 * 23 * 41 ^ 2 := by norm_num
  rw [hM,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    sigma_one_prime (by decide), sigma_one_prime (by decide), sigma_one_prime (by decide),
    sigma_one_prime (by decide), sigma_one_prime (by decide),
    ArithmeticFunction.sigma_one_apply_prime_pow (by decide)]
  norm_num [Finset.sum_range_succ]

private lemma sigma_M2 : ArithmeticFunction.sigma 1 150234045 = 298045440 := by
  have hM : (150234045 : ℕ) = 3 * 5 * 13 * 19 * 23 * 41 * 43 := by norm_num
  rw [hM,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    sigma_one_prime (by decide), sigma_one_prime (by decide), sigma_one_prime (by decide),
    sigma_one_prime (by decide), sigma_one_prime (by decide), sigma_one_prime (by decide),
    sigma_one_prime (by decide)]
  norm_num

private lemma sigma_M3 : ArithmeticFunction.sigma 1 7717837335 = 15288376320 := by
  have hM : (7717837335 : ℕ) = 3 * 5 * 13 * 19 * 23 * 41 * 47 ^ 2 := by norm_num
  rw [hM,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    sigma_one_prime (by decide), sigma_one_prime (by decide), sigma_one_prime (by decide),
    sigma_one_prime (by decide), sigma_one_prime (by decide), sigma_one_prime (by decide),
    ArithmeticFunction.sigma_one_apply_prime_pow (by decide)]
  norm_num [Finset.sum_range_succ]

private lemma sigma_M4 : ArithmeticFunction.sigma 1 164209305 = 325140480 := by
  have hM : (164209305 : ℕ) = 3 * 5 * 13 * 19 * 23 * 41 * 47 := by norm_num
  rw [hM,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    sigma_one_prime (by decide), sigma_one_prime (by decide), sigma_one_prime (by decide),
    sigma_one_prime (by decide), sigma_one_prime (by decide), sigma_one_prime (by decide),
    sigma_one_prime (by decide)]
  norm_num

private lemma coprime_M1 {q : ℕ} (hq : q.Prime) (hgt : 41 < q) : Nat.Coprime 143246415 q := by
  have hM : (143246415 : ℕ) = 3 * 5 * 13 * 19 * 23 * 41 ^ 2 := by norm_num
  rw [hM]
  exact ((((((coprime_of_lt_prime (by decide) (by omega) hq).mul_left
    (coprime_of_lt_prime (by decide) (by omega) hq)).mul_left
    (coprime_of_lt_prime (by decide) (by omega) hq)).mul_left
    (coprime_of_lt_prime (by decide) (by omega) hq)).mul_left
    (coprime_of_lt_prime (by decide) (by omega) hq)).mul_left
    ((coprime_of_lt_prime (by decide) (by omega) hq).pow_left 2))

private lemma coprime_M2 {q : ℕ} (hq : q.Prime) (hgt : 43 < q) : Nat.Coprime 150234045 q := by
  have hM : (150234045 : ℕ) = 3 * 5 * 13 * 19 * 23 * 41 * 43 := by norm_num
  rw [hM]
  exact (((((((coprime_of_lt_prime (by decide) (by omega) hq).mul_left
    (coprime_of_lt_prime (by decide) (by omega) hq)).mul_left
    (coprime_of_lt_prime (by decide) (by omega) hq)).mul_left
    (coprime_of_lt_prime (by decide) (by omega) hq)).mul_left
    (coprime_of_lt_prime (by decide) (by omega) hq)).mul_left
    (coprime_of_lt_prime (by decide) (by omega) hq)).mul_left
    (coprime_of_lt_prime (by decide) (by omega) hq))

private lemma coprime_M3 {q : ℕ} (hq : q.Prime) (hgt : 47 < q) : Nat.Coprime 7717837335 q := by
  have hM : (7717837335 : ℕ) = 3 * 5 * 13 * 19 * 23 * 41 * 47 ^ 2 := by norm_num
  rw [hM]
  exact (((((((coprime_of_lt_prime (by decide) (by omega) hq).mul_left
    (coprime_of_lt_prime (by decide) (by omega) hq)).mul_left
    (coprime_of_lt_prime (by decide) (by omega) hq)).mul_left
    (coprime_of_lt_prime (by decide) (by omega) hq)).mul_left
    (coprime_of_lt_prime (by decide) (by omega) hq)).mul_left
    (coprime_of_lt_prime (by decide) (by omega) hq)).mul_left
    ((coprime_of_lt_prime (by decide) (by omega) hq).pow_left 2))

private lemma coprime_M4 {q : ℕ} (hq : q.Prime) (hgt : 47 < q) : Nat.Coprime 164209305 q := by
  have hM : (164209305 : ℕ) = 3 * 5 * 13 * 19 * 23 * 41 * 47 := by norm_num
  rw [hM]
  exact (((((((coprime_of_lt_prime (by decide) (by omega) hq).mul_left
    (coprime_of_lt_prime (by decide) (by omega) hq)).mul_left
    (coprime_of_lt_prime (by decide) (by omega) hq)).mul_left
    (coprime_of_lt_prime (by decide) (by omega) hq)).mul_left
    (coprime_of_lt_prime (by decide) (by omega) hq)).mul_left
    (coprime_of_lt_prime (by decide) (by omega) hq)).mul_left
    (coprime_of_lt_prime (by decide) (by omega) hq))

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

private lemma sigma_mul_4 {M q1 q2 q3 q4 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h12 : q1 < q2) (h23 : q2 < q3) (h34 : q3 < q4)
    (hc1 : Nat.Coprime M q1) (hc2 : Nat.Coprime M q2)
    (hc3 : Nat.Coprime M q3) (hc4 : Nat.Coprime M q4) :
    ArithmeticFunction.sigma 1 (M * (q1 * q2 * q3 * q4)) =
      ArithmeticFunction.sigma 1 M * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) := by
  have hassoc : M * (q1 * q2 * q3 * q4) = M * q1 * q2 * q3 * q4 := by ring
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
  rw [sigma_one_mul_prime hq4 hcop4, sigma_one_mul_prime hq3 hcop3,
    sigma_one_mul_prime hq2 hcop2, sigma_one_mul_prime hq1 hc1]
  ring

private lemma prime_in_43_48 {p : ℕ} (hp : p.Prime) (hlo : 43 ≤ p) (hhi : p < 49) :
    p = 43 ∨ p = 47 := by
  interval_cases p <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hp (by decide)

end OMA.P_Erdos470_Batch2_H1

open OMA.P_Erdos470_Batch2_H1 in
theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro hclosed1 hclosed2 xs ys hfit hpp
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
  rcases xs with _ | ⟨⟨x6p, e6⟩, xs⟩; · cases hxs
  cases hxs with | cons hx6 hxs =>
  rcases xs with _ | ⟨_, _⟩; swap; · cases hxs
  rcases hx1 with ⟨_, h1p, _, h1e⟩
  rcases hx2 with ⟨_, h2p, _, h2e⟩
  rcases hx3 with ⟨_, h3p, _, h3e⟩
  rcases hx4 with ⟨_, h4p, _, h4e⟩
  rcases hx5 with ⟨_, h5p, _, h5e⟩
  rcases hx6 with ⟨_, h6p, he6, _⟩
  dsimp only at h1p h1e h2p h2e h3p h3e h4p h4e h5p h5e h6p he6
  have hx1p : x1p = 3 := h1p.symm
  have hx2p : x2p = 5 := h2p.symm
  have hx3p : x3p = 13 := h3p.symm
  have hx4p : x4p = 19 := h4p.symm
  have hx5p : x5p = 23 := h5p.symm
  have hx6p : x6p = 41 := h6p.symm
  have he1 : e1 = 1 := (h1e rfl).symm
  have he2 : e2 = 1 := (h2e rfl).symm
  have he3 : e3 = 1 := (h3e rfl).symm
  have he4 : e4 = 1 := (h4e rfl).symm
  have he5 : e5 = 1 := (h5e rfl).symm
  subst hx1p; subst hx2p; subst hx3p; subst hx4p; subst hx5p; subst hx6p
  subst he1; subst he2; subst he3; subst he4; subst he5
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | ⟨⟨p4, a4⟩,
    _ | ⟨⟨p5, a5⟩, _ | ⟨⟨p6, a6⟩, _ | _⟩⟩⟩⟩⟩⟩
  all_goals try (simp only [List.length_nil, List.length_cons] at hylen; omega)
  simp only [List.foldr_cons, List.foldr_nil] at hys
  rcases hys with ⟨hp1_ge, hp1_gt, hp1_p, hp1_odd, ha1, hys_rest⟩
  by_cases hbase2 : e6 = 1 ∧ 49 ≤ p1
  · refine hclosed2 [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (41, e6)]
      [(p1, a1), (p2, a2), (p3, a3), (p4, a4), (p5, a5), (p6, a6)]
      ⟨?_, ?_, rfl⟩ hpp hnlt hweird hdef
    · refine List.Forall₂.cons ⟨(by decide : Nat.Prime 3), rfl, le_rfl, fun _ => rfl⟩
        (List.Forall₂.cons ⟨(by decide : Nat.Prime 5), rfl, le_rfl, fun _ => rfl⟩
        (List.Forall₂.cons ⟨(by decide : Nat.Prime 13), rfl, le_rfl, fun _ => rfl⟩
        (List.Forall₂.cons ⟨(by decide : Nat.Prime 19), rfl, le_rfl, fun _ => rfl⟩
        (List.Forall₂.cons ⟨(by decide : Nat.Prime 23), rfl, le_rfl, fun _ => rfl⟩
        (List.Forall₂.cons ⟨(by decide : Nat.Prime 41), rfl, he6, fun _ => hbase2.1.symm⟩
          List.Forall₂.nil)))))
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨hbase2.2, hp1_gt, hp1_p, hp1_odd, ha1, hys_rest⟩
  · rcases hys_rest with ⟨hp2_ge, hp2_gt, hp2_p, hp2_odd, ha2, hys_tail⟩
    by_cases hbase1 : e6 = 1 ∧ p1 = 47 ∧ a1 = 1 ∧ 87 ≤ p2
    · rcases hbase1 with ⟨rfl, rfl, rfl, hp2_87⟩
      refine hclosed1 [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (41, 1), (47, 1)]
        [(p2, a2), (p3, a3), (p4, a4), (p5, a5), (p6, a6)]
        ⟨?_, ?_, rfl⟩ hpp hnlt hweird hdef
      · refine List.Forall₂.cons ⟨(by decide : Nat.Prime 3), rfl, le_rfl, fun _ => rfl⟩
          (List.Forall₂.cons ⟨(by decide : Nat.Prime 5), rfl, le_rfl, fun _ => rfl⟩
          (List.Forall₂.cons ⟨(by decide : Nat.Prime 13), rfl, le_rfl, fun _ => rfl⟩
          (List.Forall₂.cons ⟨(by decide : Nat.Prime 19), rfl, le_rfl, fun _ => rfl⟩
          (List.Forall₂.cons ⟨(by decide : Nat.Prime 23), rfl, le_rfl, fun _ => rfl⟩
          (List.Forall₂.cons ⟨(by decide : Nat.Prime 41), rfl, le_rfl, fun _ => rfl⟩
          (List.Forall₂.cons ⟨(by decide : Nat.Prime 47), rfl, le_rfl, fun _ => rfl⟩
            List.Forall₂.nil))))))
      · simp only [List.foldr_cons, List.foldr_nil]
        exact ⟨hp2_87, hp2_gt, hp2_p, hp2_odd, ha2, hys_tail⟩
    · rcases hys_tail with ⟨hp3_ge, _, hp3_p, _, ha3,
        hp4_ge, _, hp4_p, _, ha4,
        hp5_ge, _, hp5_p, _, ha5,
        hp6_ge, _, hp6_p, _, ha6, _⟩
      set n := (([(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (41, e6)] ++
        [(p1, a1), (p2, a2), (p3, a3), (p4, a4), (p5, a5), (p6, a6)]).map
        fun x : ℕ × ℕ => x.1 ^ x.2).prod
      have hn_pos : 0 < n := hweird.pos
      have hn_eq : n = 3 * 5 * 13 * 19 * 23 * 41 ^ e6 *
          (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) := by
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
      by_cases he6_ge2 : 2 ≤ e6
      · let M : ℕ := 143246415
        let d : ℕ := M * (p1 * p2 * p3 * p4 * p5)
        have h41dvd : 41 ^ 2 ∣ 41 ^ e6 := Nat.pow_dvd_pow 41 he6_ge2
        have hMdvd : M ∣ 3 * 5 * 13 * 19 * 23 * 41 ^ e6 := by
          have hMdef : M = 3 * 5 * 13 * 19 * 23 * 41 ^ 2 := by norm_num [M]
          rw [hMdef]
          exact mul_dvd_mul_left _ h41dvd
        have hQ_dvd : (p1 * p2 * p3 * p4 * p5) * p6 ∣
            p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6 :=
          mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
            (mul_dvd_mul hdvd_p1 hdvd_p2) hdvd_p3) hdvd_p4) hdvd_p5) hdvd_p6
        have hd_mul_dvd : d * p6 ∣ n := by
          rw [hn_eq]
          have hassoc : d * p6 = M * ((p1 * p2 * p3 * p4 * p5) * p6) := by
            dsimp only [d]; ring
          rw [hassoc]
          exact mul_dvd_mul hMdvd hQ_dvd
        have hd_pos : 0 < d := by
          dsimp only [d, M]
          have := hp1_p.pos; have := hp2_p.pos; have := hp3_p.pos
          have := hp4_p.pos; have := hp5_p.pos
          positivity
        have hd_mem : d ∈ n.properDivisors :=
          mem_properDivisors_of_mul_dvd hd_pos hp6_p.one_lt hn_pos hd_mul_dvd
        have hsig_lt : ArithmeticFunction.sigma 1 d < 2 * d :=
          sigma_one_lt_two_mul_of_deficient (hdef d hd_mem)
        have hsig_eq : ArithmeticFunction.sigma 1 d =
            277885440 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) := by
          dsimp only [d, M]
          rw [sigma_mul_5 hp1_p hp2_p hp3_p hp4_p hp5_p
            (by omega) (by omega) (by omega) (by omega)
            (coprime_M1 hp1_p (by omega)) (coprime_M1 hp2_p (by omega))
            (coprime_M1 hp3_p (by omega)) (coprime_M1 hp4_p (by omega))
            (coprime_M1 hp5_p (by omega)), sigma_M1]
        have hbound : M * (p1 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21 := by
          have hle : d * p6 ≤ n := Nat.le_of_dvd hn_pos hd_mul_dvd
          have heq : M * (p1 * p2 * p3 * p4 * p5 * p6) = d * p6 := by dsimp only [d]; ring
          omega
        rw [hsig_eq] at hsig_lt
        exact contra_5 (M := 143246415) (S_M := 277885440) (B := 139)
          (by decide) (by decide) (by decide) (by decide)
          hp1_p.pos (by omega) (by omega) (by omega) (by omega) (by omega)
          hbound hsig_lt
      · have he6_eq1 : e6 = 1 := by omega
        have hp1_lt49 : p1 < 49 := by
          by_contra h49
          exact hbase2 ⟨he6_eq1, by omega⟩
        have hp1_cases : p1 = 43 ∨ p1 = 47 := prime_in_43_48 hp1_p hp1_ge hp1_lt49
        rcases hp1_cases with rfl | rfl
        · let M : ℕ := 150234045
          let d : ℕ := M * (p2 * p3 * p4 * p5)
          have hMdvd : M ∣ 3 * 5 * 13 * 19 * 23 * 41 ^ e6 * 43 ^ a1 := by
            have hMdef : M = 3 * 5 * 13 * 19 * 23 * 41 ^ 1 * 43 := by norm_num [M]
            rw [hMdef, he6_eq1]
            exact mul_dvd_mul_left _ hdvd_p1
          have hQ_dvd : (p2 * p3 * p4 * p5) * p6 ∣
              p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6 :=
            mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
              (mul_dvd_mul hdvd_p2 hdvd_p3) hdvd_p4) hdvd_p5) hdvd_p6
          have hd_mul_dvd : d * p6 ∣ n := by
            rw [hn_eq]
            have hrearr : 3 * 5 * 13 * 19 * 23 * 41 ^ e6 *
                (43 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) =
                (3 * 5 * 13 * 19 * 23 * 41 ^ e6 * 43 ^ a1) *
                (p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) := by ring
            have hassoc : d * p6 = M * ((p2 * p3 * p4 * p5) * p6) := by
              dsimp only [d]; ring
            rw [hrearr, hassoc]
            exact mul_dvd_mul hMdvd hQ_dvd
          have hd_pos : 0 < d := by
            dsimp only [d, M]
            have := hp2_p.pos; have := hp3_p.pos; have := hp4_p.pos; have := hp5_p.pos
            positivity
          have hd_mem : d ∈ n.properDivisors :=
            mem_properDivisors_of_mul_dvd hd_pos hp6_p.one_lt hn_pos hd_mul_dvd
          have hsig_lt : ArithmeticFunction.sigma 1 d < 2 * d :=
            sigma_one_lt_two_mul_of_deficient (hdef d hd_mem)
          have hsig_eq : ArithmeticFunction.sigma 1 d =
              298045440 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) := by
            dsimp only [d, M]
            rw [sigma_mul_4 hp2_p hp3_p hp4_p hp5_p
              (by omega) (by omega) (by omega)
              (coprime_M2 hp2_p (by omega)) (coprime_M2 hp3_p (by omega))
              (coprime_M2 hp4_p (by omega)) (coprime_M2 hp5_p (by omega)), sigma_M2]
          have hbound : M * (p2 * p3 * p4 * p5 * p6) < 10 ^ 21 := by
            have hle : d * p6 ≤ n := Nat.le_of_dvd hn_pos hd_mul_dvd
            have heq : M * (p2 * p3 * p4 * p5 * p6) = d * p6 := by dsimp only [d]; ring
            omega
          rw [hsig_eq] at hsig_lt
          exact contra_4 (M := 150234045) (S_M := 298045440) (B := 367)
            (by decide) (by decide) (by decide) (by decide)
            hp2_p.pos (by omega) (by omega) (by omega) (by omega)
            hbound hsig_lt
        · by_cases ha1_ge2 : 2 ≤ a1
          · let M : ℕ := 7717837335
            let d : ℕ := M * (p2 * p3 * p4 * p5)
            have h47dvd : 47 ^ 2 ∣ 47 ^ a1 := Nat.pow_dvd_pow 47 ha1_ge2
            have hMdvd : M ∣ 3 * 5 * 13 * 19 * 23 * 41 ^ e6 * 47 ^ a1 := by
              have hMdef : M = 3 * 5 * 13 * 19 * 23 * 41 ^ 1 * 47 ^ 2 := by norm_num [M]
              rw [hMdef, he6_eq1]
              exact mul_dvd_mul_left _ h47dvd
            have hQ_dvd : (p2 * p3 * p4 * p5) * p6 ∣
                p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6 :=
              mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
                (mul_dvd_mul hdvd_p2 hdvd_p3) hdvd_p4) hdvd_p5) hdvd_p6
            have hd_mul_dvd : d * p6 ∣ n := by
              rw [hn_eq]
              have hrearr : 3 * 5 * 13 * 19 * 23 * 41 ^ e6 *
                  (47 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) =
                  (3 * 5 * 13 * 19 * 23 * 41 ^ e6 * 47 ^ a1) *
                  (p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) := by ring
              have hassoc : d * p6 = M * ((p2 * p3 * p4 * p5) * p6) := by
                dsimp only [d]; ring
              rw [hrearr, hassoc]
              exact mul_dvd_mul hMdvd hQ_dvd
            have hd_pos : 0 < d := by
              dsimp only [d, M]
              have := hp2_p.pos; have := hp3_p.pos; have := hp4_p.pos; have := hp5_p.pos
              positivity
            have hd_mem : d ∈ n.properDivisors :=
              mem_properDivisors_of_mul_dvd hd_pos hp6_p.one_lt hn_pos hd_mul_dvd
            have hsig_lt : ArithmeticFunction.sigma 1 d < 2 * d :=
              sigma_one_lt_two_mul_of_deficient (hdef d hd_mem)
            have hsig_eq : ArithmeticFunction.sigma 1 d =
                15288376320 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) := by
              dsimp only [d, M]
              rw [sigma_mul_4 hp2_p hp3_p hp4_p hp5_p
                (by omega) (by omega) (by omega)
                (coprime_M3 hp2_p (by omega)) (coprime_M3 hp3_p (by omega))
                (coprime_M3 hp4_p (by omega)) (coprime_M3 hp5_p (by omega)), sigma_M3]
            have hbound : M * (p2 * p3 * p4 * p5 * p6) < 10 ^ 21 := by
              have hle : d * p6 ≤ n := Nat.le_of_dvd hn_pos hd_mul_dvd
              have heq : M * (p2 * p3 * p4 * p5 * p6) = d * p6 := by dsimp only [d]; ring
              omega
            rw [hsig_eq] at hsig_lt
            exact contra_4 (M := 7717837335) (S_M := 15288376320) (B := 167)
              (by decide) (by decide) (by decide) (by decide)
              hp2_p.pos (by omega) (by omega) (by omega) (by omega)
              hbound hsig_lt
          · have ha1_eq1 : a1 = 1 := by omega
            have hp2_lt87 : p2 < 87 := by
              by_contra h87
              exact hbase1 ⟨he6_eq1, rfl, ha1_eq1, by omega⟩
            let M : ℕ := 164209305
            let d : ℕ := M * p2
            have hMdvd : M ∣ 3 * 5 * 13 * 19 * 23 * 41 ^ e6 * 47 ^ a1 := by
              have hMdef : M = 3 * 5 * 13 * 19 * 23 * 41 ^ 1 * 47 ^ 1 := by norm_num [M]
              rw [hMdef, he6_eq1, ha1_eq1]
            have hQ_dvd : p2 * p6 ∣ p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6 := by
              have hrearr : p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6 =
                  (p2 ^ a2 * p6 ^ a6) * (p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by ring
              rw [hrearr]
              exact dvd_mul_of_dvd_left (mul_dvd_mul hdvd_p2 hdvd_p6) _
            have hd_mul_dvd : d * p6 ∣ n := by
              rw [hn_eq]
              have hrearr : 3 * 5 * 13 * 19 * 23 * 41 ^ e6 *
                  (47 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) =
                  (3 * 5 * 13 * 19 * 23 * 41 ^ e6 * 47 ^ a1) *
                  (p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) := by ring
              have hassoc : d * p6 = M * (p2 * p6) := by dsimp only [d]; ring
              rw [hrearr, hassoc]
              exact mul_dvd_mul hMdvd hQ_dvd
            have hd_pos : 0 < d := by
              dsimp only [d, M]
              have := hp2_p.pos
              positivity
            have hd_mem : d ∈ n.properDivisors :=
              mem_properDivisors_of_mul_dvd hd_pos hp6_p.one_lt hn_pos hd_mul_dvd
            have hsig_lt : ArithmeticFunction.sigma 1 d < 2 * d :=
              sigma_one_lt_two_mul_of_deficient (hdef d hd_mem)
            have hsig_eq : ArithmeticFunction.sigma 1 d = 325140480 * (p2 + 1) := by
              dsimp only [d, M]
              rw [sigma_one_mul_prime hp2_p (coprime_M4 hp2_p (by omega)), sigma_M4]
            rw [hsig_eq] at hsig_lt
            dsimp only [d, M] at hsig_lt
            omega
