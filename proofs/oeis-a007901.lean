import OMAStatements.S_oeis_a007901

open OMA.S_oeis_a007901

/-- The Catalan recurrence `(k + 2) C(k + 1) = 2 (2k + 1) C(k)`, over the integers. -/
theorem bc79_cat (k : ℕ) :
    ((k : ℤ) + 2) * (catalan (k + 1) : ℤ) = 2 * (2 * (k : ℤ) + 1) * (catalan k : ℤ) := by
  have h1 : (k + 2) * catalan (k + 1) = Nat.centralBinom (k + 1) :=
    succ_mul_catalan_eq_centralBinom (k + 1)
  have h2 : (k + 1) * catalan k = Nat.centralBinom k := succ_mul_catalan_eq_centralBinom k
  have h3 : (k + 1) * Nat.centralBinom (k + 1) = 2 * (2 * k + 1) * Nat.centralBinom k :=
    Nat.succ_mul_centralBinom_succ k
  have key : (k + 1) * ((k + 2) * catalan (k + 1)) = (k + 1) * (2 * (2 * k + 1) * catalan k) := by
    rw [h1, h3, ← h2]
    ring
  have hN : (k + 2) * catalan (k + 1) = 2 * (2 * k + 1) * catalan k :=
    Nat.eq_of_mul_eq_mul_left (by omega) key
  exact_mod_cast hN

theorem bc79_s4 (j : ℕ) : s (j + 4) = -2 * (catalan (j + 3) : ℤ) := by
  unfold s
  rw [if_neg (show ¬ (j + 4 = 0) by omega), show j + 4 - 1 = j + 3 by omega]

theorem bc79_s3 (j : ℕ) : s (j + 4 - 1) = -2 * (catalan (j + 2) : ℤ) := by
  unfold s
  rw [if_neg (show ¬ (j + 4 - 1 = 0) by omega), show j + 4 - 1 - 1 = j + 2 by omega]

theorem bc79_s2 (j : ℕ) : s (j + 4 - 2) = -2 * (catalan (j + 1) : ℤ) := by
  unfold s
  rw [if_neg (show ¬ (j + 4 - 2 = 0) by omega), show j + 4 - 2 - 1 = j + 1 by omega]

/-- For `m ≥ 4`, `e m = -2 C(m-1) + 6 C(m-2) - 2 C(m-3)`. -/
theorem bc79_e (j : ℕ) :
    e (j + 4) = -2 * (catalan (j + 3) : ℤ) + 6 * (catalan (j + 2) : ℤ) -
      2 * (catalan (j + 1) : ℤ) := by
  unfold e
  rw [if_pos (show 1 ≤ j + 4 by omega), if_pos (show 2 ≤ j + 4 by omega),
    if_neg (show ¬ (j + 4 = 0) by omega), if_neg (show ¬ (j + 4 = 1) by omega),
    if_neg (show ¬ (j + 4 = 2) by omega), if_neg (show ¬ (j + 4 = 3) by omega),
    bc79_s4, bc79_s3, bc79_s2]
  ring

/-- The first-order recurrence of the hypergeometric term `e`:
`m (m - 5) e(m) = 2 (m - 3) (2m - 7) e(m - 1)` with `m = j + 5`. -/
theorem bc79_erec (j : ℕ) :
    ((j : ℤ) + 5) * (j : ℤ) * e (j + 5) = 2 * ((j : ℤ) + 2) * (2 * (j : ℤ) + 3) * e (j + 4) := by
  have h5 : e (j + 5) = -2 * (catalan (j + 4) : ℤ) + 6 * (catalan (j + 3) : ℤ) -
      2 * (catalan (j + 2) : ℤ) := bc79_e (j + 1)
  have h4 := bc79_e j
  have c1 : (((j + 1 : ℕ) : ℤ) + 2) * (catalan (j + 2) : ℤ) =
      2 * (2 * ((j + 1 : ℕ) : ℤ) + 1) * (catalan (j + 1) : ℤ) := bc79_cat (j + 1)
  have c2 : (((j + 2 : ℕ) : ℤ) + 2) * (catalan (j + 3) : ℤ) =
      2 * (2 * ((j + 2 : ℕ) : ℤ) + 1) * (catalan (j + 2) : ℤ) := bc79_cat (j + 2)
  have c3 : (((j + 3 : ℕ) : ℤ) + 2) * (catalan (j + 4) : ℤ) =
      2 * (2 * ((j + 3 : ℕ) : ℤ) + 1) * (catalan (j + 3) : ℤ) := bc79_cat (j + 3)
  push_cast at c1 c2 c3
  rw [h5, h4]
  linear_combination (-2 * (j : ℤ)) * c3 + (6 * ((j : ℤ) + 1)) * c2 + (-2 * ((j : ℤ) + 2)) * c1

theorem OMA.solution : type_of% @OMA.S_oeis_a007901.main := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 8 := ⟨n - 8, by omega⟩
  rw [show j + 8 - 1 = j + 7 by omega, show j + 8 - 2 = j + 6 by omega,
    show j + 8 - 3 = j + 5 by omega, show j + 8 - 4 = j + 4 by omega]
  have r8 : a (j + 8) = e (j + 5) + 7 * a (j + 7) - 14 * a (j + 6) + 9 * a (j + 5) := rfl
  have r7 : a (j + 7) = e (j + 4) + 7 * a (j + 6) - 14 * a (j + 5) + 9 * a (j + 4) := rfl
  have he := bc79_erec j
  push_cast
  linear_combination (((j : ℤ) + 5) * (j : ℤ)) * r8 -
    (2 * ((j : ℤ) + 2) * (2 * (j : ℤ) + 3)) * r7 + he
