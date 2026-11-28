import OMAStatements.S_oeis_a277798

namespace OMA.S_oeis_a277798

open PowerSeries

theorem bc_tb1 (k : ℕ) : Nat.testBit 1 k = decide (k = 0) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · decide
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1)
      (Nat.pow_le_pow_right (by norm_num) (show 1 ≤ k by omega)))]
    exact (decide_eq_false (by omega)).symm

/-- Rule 1: a cell is ON at the next stage iff it and its four neighbours are OFF. -/
theorem bc_step (t : ℕ) (P Q : ℤ → ℤ → Prop) [∀ x y, Decidable (P x y)]
    [∀ x y, Decidable (Q x y)]
    (hP : ∀ x y, cell 1 t x y = decide (P x y))
    (hQ : ∀ x y, Q x y ↔
      (¬ P x y ∧ ¬ P (x + 1) y ∧ ¬ P (x - 1) y ∧ ¬ P x (y + 1) ∧ ¬ P x (y - 1))) :
    ∀ x y, cell 1 (t + 1) x y = decide (Q x y) := by
  intro x y
  show Nat.testBit 1 _ = _
  rw [bc_tb1, hP, hP, hP, hP, hP]
  apply Bool.decide_congr
  rw [hQ]
  by_cases h1 : P x y <;> by_cases h2 : P (x + 1) y <;> by_cases h3 : P (x - 1) y <;>
    by_cases h4 : P x (y + 1) <;> by_cases h5 : P x (y - 1) <;> simp [h1, h2, h3, h4, h5]

/-- Even stages: only the origin is ON. -/
def bcE (x y : ℤ) : Prop := x = 0 ∧ y = 0

instance (x y : ℤ) : Decidable (bcE x y) := by unfold bcE; infer_instance

/-- Odd stages: ON outside the closed diamond of radius one. -/
def bcO (x y : ℤ) : Prop :=
  ¬ bcE x y ∧ ¬ bcE (x + 1) y ∧ ¬ bcE (x - 1) y ∧ ¬ bcE x (y + 1) ∧ ¬ bcE x (y - 1)

instance (x y : ℤ) : Decidable (bcO x y) := by unfold bcO; infer_instance

theorem bc_odd_of_even (t : ℕ) (h : ∀ x y, cell 1 t x y = decide (bcE x y)) :
    ∀ x y, cell 1 (t + 1) x y = decide (bcO x y) :=
  bc_step t bcE bcO h (fun x y => Iff.rfl)

theorem bc_even_of_odd (t : ℕ) (h : ∀ x y, cell 1 t x y = decide (bcO x y)) :
    ∀ x y, cell 1 (t + 1) x y = decide (bcE x y) := by
  apply bc_step t bcO bcE h
  intro x y
  rcases (show (x ≤ -2 ∨ 2 ≤ x ∨ y ≤ -2 ∨ 2 ≤ y) ∨ ((-1 ≤ x ∧ x ≤ 1) ∧ (-1 ≤ y ∧ y ≤ 1)) by
    omega) with hfar | ⟨⟨hx1, hx2⟩, hy1, hy2⟩
  · have hO : bcO x y := by
      unfold bcO bcE
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
    have hE : ¬ bcE x y := by unfold bcE; omega
    exact iff_of_false hE (fun hh => hh.1 hO)
  · interval_cases x <;> interval_cases y <;> decide

theorem bc_pat (m : ℕ) : (∀ x y, cell 1 (2 * m) x y = decide (bcE x y)) ∧
    (∀ x y, cell 1 (2 * m + 1) x y = decide (bcO x y)) := by
  induction m with
  | zero => exact ⟨fun x y => rfl, bc_odd_of_even 0 (fun x y => rfl)⟩
  | succ m ih =>
    have h2 : ∀ x y, cell 1 (2 * (m + 1)) x y = decide (bcE x y) := by
      have h := bc_even_of_odd (2 * m + 1) ih.2
      intro x y
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
      exact h x y
    exact ⟨h2, bc_odd_of_even (2 * (m + 1)) h2⟩

theorem bc_ax_even (m k : ℕ) : cell 1 (2 * m) (k : ℤ) 0 = decide (k = 0) := by
  rw [(bc_pat m).1]
  apply Bool.decide_congr
  unfold bcE
  constructor
  · intro h
    exact_mod_cast h.1
  · intro h
    exact ⟨by simp [h], rfl⟩

theorem bc_ax_odd (m k : ℕ) : cell 1 (2 * m + 1) (k : ℤ) 0 = decide (2 ≤ k) := by
  rw [(bc_pat m).2]
  apply Bool.decide_congr
  unfold bcO bcE
  constructor
  · rintro ⟨h1, -, h3, -, -⟩
    omega
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem bc_a_even (m : ℕ) : a (2 * m) = 10 ^ (2 * m) := by
  unfold a
  rw [Finset.sum_eq_single 0]
  · rw [bc_ax_even]
    simp
  · intro k _ hk
    rw [bc_ax_even]
    simp [hk]
  · intro h
    simp at h

/-- The odd-stage reading: ones at the cells `2, ..., N`. -/
def bcS (N : ℕ) : ℤ := ∑ k ∈ Finset.range (N + 1), (if 2 ≤ k then (10 : ℤ) ^ (N - k) else 0)

theorem bc_a_odd (m : ℕ) : a (2 * m + 1) = bcS (2 * m + 1) := by
  unfold a bcS
  apply Finset.sum_congr rfl
  intro k _
  rw [bc_ax_odd]
  by_cases h : 2 ≤ k <;> simp [h]

theorem bcS_succ (N : ℕ) (hN : 1 ≤ N) : bcS (N + 1) = 10 * bcS N + 1 := by
  unfold bcS
  rw [Finset.sum_range_succ _ (N + 1), Finset.mul_sum, if_pos (show 2 ≤ N + 1 by omega),
    Nat.sub_self, pow_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  by_cases h : 2 ≤ k
  · rw [if_pos h, if_pos h, show N + 1 - k = N - k + 1 by omega, pow_succ]
    ring
  · rw [if_neg h, if_neg h, mul_zero]

theorem bcS_formula (N : ℕ) : 9 * bcS (N + 1) = 10 ^ N - 1 := by
  induction N with
  | zero => first | decide | norm_num [bcS, Finset.sum_range_succ]
  | succ N ih =>
    rw [bcS_succ (N + 1) (by omega), pow_succ]
    linear_combination 10 * ih

theorem bc_e1 (m : ℕ) : (-10 : ℚ) ^ (2 * m) = 100 ^ m := by
  rw [pow_mul]
  norm_num

theorem bc_e2 (m : ℕ) : (-1 : ℚ) ^ (2 * m) = 1 := by
  rw [pow_mul]
  norm_num

theorem bc_e3 (m : ℕ) : (10 : ℚ) ^ (2 * m) = 100 ^ m := by
  rw [pow_mul]
  norm_num

theorem bc_closed (n : ℕ) :
    (a n : ℚ) = (-10 + 89 * (-10 : ℚ) ^ n + 10 * (-1 : ℚ) ^ n + 91 * (10 : ℚ) ^ n) / 180 := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [bc_a_even]
    push_cast
    rw [bc_e1, bc_e2, bc_e3]
    ring
  · rw [bc_a_odd]
    have hS : (9 : ℚ) * (bcS (2 * m + 1) : ℚ) = (10 : ℚ) ^ (2 * m) - 1 := by
      exact_mod_cast bcS_formula (2 * m)
    rw [bc_e3] at hS
    rw [pow_succ (-10 : ℚ) (2 * m), pow_succ (-1 : ℚ) (2 * m), pow_succ (10 : ℚ) (2 * m),
      bc_e1, bc_e2, bc_e3]
    linear_combination (1 / 9 : ℚ) * hS

theorem bc_recur (n : ℕ) (hn : 4 ≤ n) : (a n : ℚ) = 101 * a (n - 2) - 100 * a (n - 4) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  rw [show k + 4 - 2 = k + 2 by omega, show k + 4 - 4 = k by omega, bc_closed (k + 4),
    bc_closed (k + 2), bc_closed k]
  simp only [pow_add]
  ring

theorem bc_a0 : a 0 = 1 := by
  first | simpa using bc_a_even 0 | decide

theorem bc_a2 : a 2 = 100 := by
  first | simpa using bc_a_even 1 | decide

theorem bc_a1 : a 1 = 0 := by
  first | (rw [show (1 : ℕ) = 2 * 0 + 1 from rfl, bc_a_odd]; decide) | decide

theorem bc_a3 : a 3 = 11 := by
  first | (rw [show (3 : ℕ) = 2 * 1 + 1 from rfl, bc_a_odd]; decide) | decide

theorem bc_gf : PowerSeries.mk (fun n => (a n : ℚ)) *
    ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) : PowerSeries ℚ) = 1 - X ^ 2 + 11 * X ^ 3 := by
  set A : PowerSeries ℚ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  have c101 : (C (101 : ℚ) : PowerSeries ℚ) = 101 := map_ofNat C 101
  have c100 : (C (100 : ℚ) : PowerSeries ℚ) = 100 := map_ofNat C 100
  have c11 : (C (11 : ℚ) : PowerSeries ℚ) = 11 := map_ofNat C 11
  have hD : A * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X)) =
      A - C 101 * (A * X ^ 2) + C 100 * (A * X ^ 4) := by
    rw [c101, c100]
    ring
  have hN : (1 - X ^ 2 + 11 * X ^ 3 : PowerSeries ℚ) = 1 - X ^ 2 + C 11 * X ^ 3 := by
    rw [c11]
  rw [hD, hN]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', hA, coeff_mk, coeff_one,
    coeff_X_pow, coeff_C]
  rcases Nat.lt_or_ge n 4 with h | h
  · interval_cases n <;> norm_num [bc_a0, bc_a1, bc_a2, bc_a3]
  · have r := bc_recur n h
    simp only [show 2 ≤ n by omega, show 4 ≤ n by omega, show 3 ≤ n by omega, if_true,
      show n ≠ 0 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n - 3 ≠ 0 by omega,
      if_false]
    linear_combination r

end OMA.S_oeis_a277798

theorem OMA.solution : type_of% @OMA.S_oeis_a277798.main :=
  ⟨OMA.S_oeis_a277798.bc_gf, OMA.S_oeis_a277798.bc_recur, OMA.S_oeis_a277798.bc_closed⟩
