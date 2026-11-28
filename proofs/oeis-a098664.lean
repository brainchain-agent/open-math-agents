import OMAStatements.S_oeis_a098664

theorem bc_even (k : ℕ) : OMA.S_oeis_a098664.a (2 * k) =
    ((2 * k).factorial : ℚ) * 2 ^ (2 * k) / ((k.factorial : ℚ) ^ 2) := by
  have h1 : Even (2 * k) := even_two_mul k
  have h2 : ¬ Odd (2 * k) := Nat.not_odd_iff_even.2 h1
  have h3 : 2 * k / 2 = k := by omega
  simp only [OMA.S_oeis_a098664.a, OMA.S_oeis_a098664.i0, OMA.S_oeis_a098664.i1, if_pos h1,
    if_neg h2, h3]
  ring

theorem bc_odd (k : ℕ) : OMA.S_oeis_a098664.a (2 * k + 1) =
    ((2 * k + 1).factorial : ℚ) * 2 ^ (2 * k + 1) /
      (2 * (k.factorial : ℚ) * ((k + 1).factorial : ℚ)) := by
  have h1 : Odd (2 * k + 1) := odd_two_mul_add_one k
  have h2 : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.2 h1
  have h3 : (2 * k + 1 - 1) / 2 = k := by omega
  have h4 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  simp only [OMA.S_oeis_a098664.a, OMA.S_oeis_a098664.i0, OMA.S_oeis_a098664.i1, if_pos h1,
    if_neg h2, h3, h4]
  first
  | ring
  | (field_simp; ring)

theorem OMA.solution : type_of% @OMA.S_oeis_a098664.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hf : ∀ i : ℕ, (i.factorial : ℚ) ≠ 0 := fun i => by positivity
  rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [show j + j + 3 = 2 * (j + 1) + 1 by ring,
      show 2 * (j + 1) + 1 - 1 = 2 * (j + 1) by omega,
      show 2 * (j + 1) + 1 - 2 = 2 * j + 1 by omega,
      show 2 * (j + 1) + 1 - 3 = 2 * j by omega,
      bc_odd, bc_even, bc_odd, bc_even]
    have f1 : ((2 * j + 1).factorial : ℚ) = (2 * j + 1) * (2 * j).factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have f2 : ((2 * (j + 1)).factorial : ℚ) = (2 * j + 2) * (2 * j + 1) * (2 * j).factorial := by
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have f3 : ((2 * (j + 1) + 1).factorial : ℚ) =
        (2 * j + 3) * (2 * j + 2) * (2 * j + 1) * (2 * j).factorial := by
      rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ]
      push_cast; ring
    have g1 : ((j + 1).factorial : ℚ) = (j + 1) * j.factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have g2 : ((j + 1 + 1).factorial : ℚ) = (j + 2) * (j + 1) * j.factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    rw [f3, f2, f1, g2, g1]
    have h1 := hf j
    have h2 := hf (2 * j)
    push_cast
    field_simp
    ring
  · rw [show 2 * j + 1 + 3 = 2 * (j + 2) by ring,
      show 2 * (j + 2) - 1 = 2 * (j + 1) + 1 by omega,
      show 2 * (j + 2) - 2 = 2 * (j + 1) by omega,
      show 2 * (j + 2) - 3 = 2 * j + 1 by omega,
      bc_even, bc_odd, bc_even, bc_odd]
    have f1 : ((2 * (j + 1)).factorial : ℚ) = (2 * j + 2) * (2 * j + 1).factorial := by
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Nat.factorial_succ]; push_cast; ring
    have f2 : ((2 * (j + 1) + 1).factorial : ℚ) =
        (2 * j + 3) * (2 * j + 2) * (2 * j + 1).factorial := by
      rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have f3 : ((2 * (j + 2)).factorial : ℚ) =
        (2 * j + 4) * (2 * j + 3) * (2 * j + 2) * (2 * j + 1).factorial := by
      rw [show 2 * (j + 2) = 2 * j + 1 + 1 + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ]
      push_cast; ring
    have g1 : ((j + 1).factorial : ℚ) = (j + 1) * j.factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have g2 : ((j + 1 + 1).factorial : ℚ) = (j + 2) * (j + 1) * j.factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have g3 : ((j + 2).factorial : ℚ) = (j + 2) * (j + 1) * j.factorial := by
      rw [show j + 2 = j + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    rw [f3, f2, f1, g3]
    try rw [g2]
    rw [g1]
    have h1 := hf j
    have h2 := hf (2 * j + 1)
    push_cast
    field_simp
    ring
