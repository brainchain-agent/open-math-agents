import OMAStatements.S_oeis_a023864
import Mathlib

open Finset PowerSeries

namespace OMA.S_oeis_a023864

-- Plan: with e(2m) = m F(m) and e(2m+1) = (m+1) F(m+2), the definition gives
-- a(N+2) = a(N+1) + a(N) + e(N+2), so (1 - X - X^2) A = E; and the even and odd parts of
-- e each satisfy the recurrence of (1 - Y - Y^2)^2, so (1 - X^2 - X^4)^2 E = X + X^2 + 2X^3 + X^6.

def bcE (n : ℕ) : ℤ :=
  if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) * (Nat.fib (n / 2) : ℤ)
  else ((n / 2 + 1 : ℕ) : ℤ) * (Nat.fib (n / 2 + 2) : ℤ)

theorem bcE_even (m : ℕ) : bcE (2 * m) = ((m : ℕ) : ℤ) * (Nat.fib m : ℤ) := by
  have h : 2 * m % 2 = 0 := by omega
  have h2 : 2 * m / 2 = m := by omega
  unfold bcE
  rw [if_pos h, h2]

theorem bcE_odd (m : ℕ) : bcE (2 * m + 1) = ((m + 1 : ℕ) : ℤ) * (Nat.fib (m + 2) : ℤ) := by
  have h : ¬ ((2 * m + 1) % 2 = 0) := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  unfold bcE
  rw [if_neg h, h2]

theorem bc_a_eq (N : ℕ) :
    a023864 N = ∑ i ∈ Icc 1 ((N + 1) / 2), (i : ℤ) * (Nat.fib (N + 2 - i) : ℤ) := by
  unfold a023864
  split_ifs with h
  · subst h
    first
    | rfl
    | decide
    | simp
  · rfl

theorem bc_rec (N : ℕ) : a023864 (N + 2) - a023864 (N + 1) - a023864 N = bcE (N + 2) := by
  rw [bc_a_eq, bc_a_eq, bc_a_eq]
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
  · have k1 : (2 * m + 2 + 1) / 2 = m + 1 := by omega
    have k2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have k3 : (2 * m + 1) / 2 = m := by omega
    rw [k1, k2, k3]
    have hsplit : ∑ i ∈ Icc 1 (m + 1), (i : ℤ) * (Nat.fib (2 * m + 2 + 2 - i) : ℤ) =
        ∑ i ∈ Icc 1 (m + 1), (i : ℤ) * (Nat.fib (2 * m + 1 + 2 - i) : ℤ) +
        ∑ i ∈ Icc 1 (m + 1), (i : ℤ) * (Nat.fib (2 * m + 2 - i) : ℤ) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_Icc] at hi
      have e1 : 2 * m + 2 + 2 - i = (2 * m + 2 - i) + 2 := by omega
      have e2 : 2 * m + 1 + 2 - i = (2 * m + 2 - i) + 1 := by omega
      rw [e1, e2, Nat.fib_add_two]
      push_cast
      ring
    have htop : ∑ i ∈ Icc 1 (m + 1), (i : ℤ) * (Nat.fib (2 * m + 2 - i) : ℤ) =
        ∑ i ∈ Icc 1 m, (i : ℤ) * (Nat.fib (2 * m + 2 - i) : ℤ) +
          ((m + 1 : ℕ) : ℤ) * (Nat.fib (m + 1) : ℤ) := by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      rw [show 2 * m + 2 - (m + 1) = m + 1 by omega]
    have hE : bcE (2 * m + 2) = ((m + 1 : ℕ) : ℤ) * (Nat.fib (m + 1) : ℤ) := by
      rw [show 2 * m + 2 = 2 * (m + 1) by ring, bcE_even]
    rw [hsplit, htop, hE]
    ring
  · have k1 : (2 * m + 1 + 2 + 1) / 2 = m + 2 := by omega
    have k2 : (2 * m + 1 + 1 + 1) / 2 = m + 1 := by omega
    have k3 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [k1, k2, k3]
    have hsplit : ∑ i ∈ Icc 1 (m + 2), (i : ℤ) * (Nat.fib (2 * m + 1 + 2 + 2 - i) : ℤ) =
        ∑ i ∈ Icc 1 (m + 2), (i : ℤ) * (Nat.fib (2 * m + 1 + 1 + 2 - i) : ℤ) +
        ∑ i ∈ Icc 1 (m + 2), (i : ℤ) * (Nat.fib (2 * m + 1 + 2 - i) : ℤ) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_Icc] at hi
      have e1 : 2 * m + 1 + 2 + 2 - i = (2 * m + 1 + 2 - i) + 2 := by omega
      have e2 : 2 * m + 1 + 1 + 2 - i = (2 * m + 1 + 2 - i) + 1 := by omega
      rw [e1, e2, Nat.fib_add_two]
      push_cast
      ring
    have htop1 : ∑ i ∈ Icc 1 (m + 2), (i : ℤ) * (Nat.fib (2 * m + 1 + 1 + 2 - i) : ℤ) =
        ∑ i ∈ Icc 1 (m + 1), (i : ℤ) * (Nat.fib (2 * m + 1 + 1 + 2 - i) : ℤ) +
          ((m + 1 + 1 : ℕ) : ℤ) * (Nat.fib (m + 2) : ℤ) := by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1 + 1)]
      rw [show 2 * m + 1 + 1 + 2 - (m + 1 + 1) = m + 2 by omega]
    have htop2 : ∑ i ∈ Icc 1 (m + 2), (i : ℤ) * (Nat.fib (2 * m + 1 + 2 - i) : ℤ) =
        ∑ i ∈ Icc 1 (m + 1), (i : ℤ) * (Nat.fib (2 * m + 1 + 2 - i) : ℤ) +
          ((m + 1 + 1 : ℕ) : ℤ) * (Nat.fib (m + 1) : ℤ) := by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1 + 1)]
      rw [show 2 * m + 1 + 2 - (m + 1 + 1) = m + 1 by omega]
    have hE : bcE (2 * m + 1 + 2) = ((m + 1 + 1 : ℕ) : ℤ) * (Nat.fib (m + 1 + 2) : ℤ) := by
      rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring, bcE_odd]
    have hf : Nat.fib (m + 1 + 2) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
    rw [hsplit, htop1, htop2, hE, hf]
    push_cast
    ring

theorem bc_rec2 (n : ℕ) :
    bcE (n + 8) - 2 * bcE (n + 6) - bcE (n + 4) + 2 * bcE (n + 2) + bcE n = 0 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [show 2 * m + 8 = 2 * (m + 4) by ring, show 2 * m + 6 = 2 * (m + 3) by ring,
      show 2 * m + 4 = 2 * (m + 2) by ring, show 2 * m + 2 = 2 * (m + 1) by ring,
      bcE_even, bcE_even, bcE_even, bcE_even, bcE_even]
    have f2 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
    have f3 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
    have f4 : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
    rw [f4, f3, f2]
    push_cast
    ring
  · rw [show 2 * m + 1 + 8 = 2 * (m + 4) + 1 by ring, show 2 * m + 1 + 6 = 2 * (m + 3) + 1 by ring,
      show 2 * m + 1 + 4 = 2 * (m + 2) + 1 by ring, show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring,
      bcE_odd, bcE_odd, bcE_odd, bcE_odd, bcE_odd]
    have g0 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
    have g1 : Nat.fib (m + 1 + 2) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
    have g2 : Nat.fib (m + 2 + 2) = Nat.fib (m + 2) + Nat.fib (m + 1 + 2) := Nat.fib_add_two
    have g3 : Nat.fib (m + 3 + 2) = Nat.fib (m + 1 + 2) + Nat.fib (m + 2 + 2) := Nat.fib_add_two
    have g4 : Nat.fib (m + 4 + 2) = Nat.fib (m + 2 + 2) + Nat.fib (m + 3 + 2) := Nat.fib_add_two
    rw [g4, g3, g2, g1, g0]
    push_cast
    ring

theorem bc_step1 :
    ((1 : PowerSeries ℤ) - X - X ^ 2) * PowerSeries.mk a023864 = PowerSeries.mk bcE := by
  ext n
  rw [show ((1 : PowerSeries ℤ) - X - X ^ 2) * PowerSeries.mk a023864 =
      PowerSeries.mk a023864 - X ^ 1 * PowerSeries.mk a023864 -
        X ^ 2 * PowerSeries.mk a023864 by ring]
  simp only [map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  by_cases hn : n < 2
  · interval_cases n
    · first
      | decide
      | (simp [a023864, bcE]; done)
    · first
      | decide
      | (simp [a023864, bcE]; done)
      | (norm_num [a023864, bcE]; done)
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have c1 : 1 ≤ k + 2 := by omega
    have c2 : 2 ≤ k + 2 := by omega
    have d1 : k + 2 - 1 = k + 1 := by omega
    have d2 : k + 2 - 2 = k := by omega
    rw [if_pos c1, if_pos c2, d1, d2]
    exact bc_rec k

theorem bc_step2 :
    ((1 : PowerSeries ℤ) - X ^ 2 - X ^ 4) ^ 2 * PowerSeries.mk bcE =
      X + X ^ 2 + 2 * X ^ 3 + X ^ 6 := by
  ext n
  rw [show ((1 : PowerSeries ℤ) - X ^ 2 - X ^ 4) ^ 2 * PowerSeries.mk bcE =
      PowerSeries.mk bcE - X ^ 2 * PowerSeries.mk bcE - X ^ 2 * PowerSeries.mk bcE -
        X ^ 4 * PowerSeries.mk bcE + X ^ 6 * PowerSeries.mk bcE + X ^ 6 * PowerSeries.mk bcE +
        X ^ 8 * PowerSeries.mk bcE by ring]
  rw [show (X + X ^ 2 + 2 * X ^ 3 + X ^ 6 : PowerSeries ℤ) =
      X ^ 1 + X ^ 2 + X ^ 3 + X ^ 3 + X ^ 6 by ring]
  simp only [map_add, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk,
    PowerSeries.coeff_X_pow]
  by_cases hn : n < 8
  · interval_cases n
    all_goals first
      | decide
      | (simp [bcE]; done)
      | (norm_num [bcE]; done)
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
    have c2 : 2 ≤ k + 8 := by omega
    have c4 : 4 ≤ k + 8 := by omega
    have c6 : 6 ≤ k + 8 := by omega
    have c8 : 8 ≤ k + 8 := by omega
    have d2 : k + 8 - 2 = k + 6 := by omega
    have d4 : k + 8 - 4 = k + 4 := by omega
    have d6 : k + 8 - 6 = k + 2 := by omega
    have d8 : k + 8 - 8 = k := by omega
    have n1 : ¬ (k + 8 = 1) := by omega
    have n2 : ¬ (k + 8 = 2) := by omega
    have n3 : ¬ (k + 8 = 3) := by omega
    have n6 : ¬ (k + 8 = 6) := by omega
    rw [if_pos c2, if_pos c4, if_pos c6, if_pos c8, d2, d4, d6, d8, if_neg n1, if_neg n2,
      if_neg n3, if_neg n6]
    have h := bc_rec2 k
    linarith

end OMA.S_oeis_a023864

theorem OMA.solution : type_of% @OMA.S_oeis_a023864.main := by
  calc ((1 - X - X ^ 2) * (1 - X ^ 2 - X ^ 4) ^ 2 : PowerSeries ℤ) *
        PowerSeries.mk OMA.S_oeis_a023864.a023864
      = (1 - X ^ 2 - X ^ 4) ^ 2 * ((1 - X - X ^ 2) * PowerSeries.mk OMA.S_oeis_a023864.a023864) := by
        ring
    _ = (1 - X ^ 2 - X ^ 4) ^ 2 * PowerSeries.mk OMA.S_oeis_a023864.bcE := by
        rw [OMA.S_oeis_a023864.bc_step1]
    _ = X + X ^ 2 + 2 * X ^ 3 + X ^ 6 := OMA.S_oeis_a023864.bc_step2
