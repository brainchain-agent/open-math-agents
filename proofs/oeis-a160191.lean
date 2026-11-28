import OMAStatements.S_oeis_a160191

open OMA.S_oeis_a160191

namespace OMA.P_oeis_a160191

/-- The pair of Lucas numbers reduced mod 8. -/
def rm (n : ℕ) : ℕ × ℕ := ((lucasPair n).1 % 8, (lucasPair n).2 % 8)

lemma rm_succ (n : ℕ) : rm (n + 1) = ((rm n).2, ((rm n).1 + (rm n).2) % 8) := by
  simp only [rm, lucasPair]
  congr 1
  rw [Nat.add_mod]

lemma rm_periodic (n : ℕ) : rm (n + 12) = rm n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n + 1 + 12 = n + 12 + 1 by omega, rm_succ, ih, ← rm_succ]

lemma residue_periodic (n : ℕ) : residue (n + 12) = residue n := by
  have h := congrArg Prod.fst (rm_periodic n)
  simpa [rm, residue] using h

lemma ec_periodic (r n : ℕ) : earlierCount r (n + 12) = earlierCount r n + earlierCount r 12 := by
  induction n with
  | zero =>
    rw [show earlierCount r 0 = 0 from rfl, Nat.zero_add, Nat.zero_add]
  | succ n ih =>
    have e1 : earlierCount r (n + 12 + 1) =
        earlierCount r (n + 12) + if residue (n + 12) = r then 1 else 0 := rfl
    have e2 : earlierCount r (n + 1) = earlierCount r n + if residue n = r then 1 else 0 := rfl
    rw [show n + 1 + 12 = n + 12 + 1 by omega, e1, ih, residue_periodic, e2]
    ring

lemma term_periodic (n : ℕ) : term (n + 12) = term n + 8 * earlierCount (residue n) 12 := by
  unfold term
  rw [residue_periodic, ec_periodic]
  ring

lemma c_shift (n : ℕ) : earlierCount (residue (n + 6)) 12 = earlierCount (residue n) 12 := by
  refine Nat.strong_induction_on n ?_
  intro n ih
  by_cases hn : n < 12
  · interval_cases n <;> decide
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
    rw [show m + 12 + 6 = m + 6 + 12 by omega, residue_periodic, residue_periodic]
    exact ih m (by omega)

lemma half_step (n : ℕ) : term (n + 6) = term n + 4 * earlierCount (residue n) 12 := by
  refine Nat.strong_induction_on n ?_
  intro n ih
  by_cases hn : n < 12
  · interval_cases n <;> decide
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
    have h1 := ih m (by omega)
    have h2 := term_periodic (m + 6)
    have h3 := term_periodic m
    have h4 := c_shift m
    rw [show m + 12 + 6 = m + 6 + 12 by omega, h2, residue_periodic, h3, h1, h4]
    ring

end OMA.P_oeis_a160191

open OMA.P_oeis_a160191 in
theorem OMA.solution : type_of% @OMA.S_oeis_a160191.main := by
  intro n
  have h1 := term_periodic n
  have h2 := half_step n
  rw [h1, h2]
  push_cast
  ring
