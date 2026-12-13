import OMAReductions.R_Erdos456_erdos_456_parts_iii_R2

/-!
# Proof of `Erdos456.erdos_456.parts.iii.R2.H1`

We prove that for every prime `q ≥ 3`, the least positive integer `k` such that `(q - 1) ∣ φ(k)`
equals `q`. By `Nat.totient_prime`, `k = q` satisfies the divisibility condition, giving `m (q - 1) ≤ q`.
Conversely, extracting positivity and divisibility for `sInf S` via `Nat.sInf_mem` gives
`q - 1 ≤ φ(sInf S)`. The case `sInf S = 1` is ruled out by `φ(1) = 1 < 2 ≤ q - 1`, and for
`sInf S ≥ 2` the strict inequality `φ(sInf S) < sInf S` yields `q ≤ sInf S`.
-/

theorem OMA.solution : OMA.R_Erdos456_erdos_456_parts_iii_R2.H1 := by
  intro q hq hq3
  unfold Erdos456.m
  let S : Set ℕ := {k : ℕ | 0 < k ∧ q - 1 ∣ Nat.totient k}
  change sInf S = q
  have hmem : q ∈ S := ⟨hq.pos, by rw [Nat.totient_prime hq]⟩
  refine le_antisymm (Nat.sInf_le hmem) ?_
  obtain ⟨hkpos, hdvd⟩ := Nat.sInf_mem ⟨q, hmem⟩
  have hle : q - 1 ≤ Nat.totient (sInf S) := Nat.le_of_dvd (Nat.totient_pos.mpr hkpos) hdvd
  rcases eq_or_ne (sInf S) 1 with h1 | hk1
  · rw [h1, Nat.totient_one] at hle
    omega
  · have hlt : Nat.totient (sInf S) < sInf S := Nat.totient_lt (sInf S) (by omega)
    omega
