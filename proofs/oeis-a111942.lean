import OMAStatements.S_oeis_a111942

namespace BC4C

open OMA.S_oeis_a111942

theorem a_odd (j : ℕ) : a (2 * j + 1) = (j.factorial : ℤ) * (j.factorial : ℤ) := by
  unfold a
  rw [if_neg (by omega : ¬ (2 * j + 1 = 0)), show 2 * j + 1 - 1 = 2 * j by omega,
    show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega, pow_mul, neg_one_sq, one_pow,
    one_mul] <;> ring

theorem a_even (j : ℕ) :
    a (2 * j + 2) = -((j.factorial : ℤ) * ((j + 1).factorial : ℤ)) := by
  unfold a
  rw [if_neg (by omega : ¬ (2 * j + 2 = 0)), show 2 * j + 2 - 1 = 2 * j + 1 by omega,
    show (2 * j + 1) / 2 = j by omega, show (2 * j + 2) / 2 = j + 1 by omega, pow_succ, pow_mul,
    neg_one_sq, one_pow] <;> ring

end BC4C

open OMA.S_oeis_a111942

theorem OMA.solution : type_of% @OMA.S_oeis_a111942.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
  push_cast
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · have e3 : a (2 * j + 3) = ((j + 1).factorial : ℤ) * ((j + 1).factorial : ℤ) := by
      have h := BC4C.a_odd (j + 1)
      rw [show 2 * (j + 1) + 1 = 2 * j + 3 by ring] at h
      exact h
    have e2 : a (2 * j + 2) = -((j.factorial : ℤ) * ((j + 1).factorial : ℤ)) := BC4C.a_even j
    have e1 : a (2 * j + 1) = (j.factorial : ℤ) * (j.factorial : ℤ) := BC4C.a_odd j
    rw [e3, e2, e1, Nat.factorial_succ]
    push_cast
    ring
  · have e3 : a (2 * j + 1 + 3) =
        -(((j + 1).factorial : ℤ) * ((j + 1 + 1).factorial : ℤ)) := by
      have h := BC4C.a_even (j + 1)
      rw [show 2 * (j + 1) + 2 = 2 * j + 1 + 3 by ring] at h
      exact h
    have e2 : a (2 * j + 1 + 2) = ((j + 1).factorial : ℤ) * ((j + 1).factorial : ℤ) := by
      have h := BC4C.a_odd (j + 1)
      rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring] at h
      exact h
    have e1 : a (2 * j + 1 + 1) = -((j.factorial : ℤ) * ((j + 1).factorial : ℤ)) := by
      have h := BC4C.a_even j
      rw [show 2 * j + 2 = 2 * j + 1 + 1 by ring] at h
      exact h
    rw [e3, e2, e1, Nat.factorial_succ (j + 1), Nat.factorial_succ j]
    push_cast
    ring
