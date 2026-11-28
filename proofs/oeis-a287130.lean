import OMAStatements.S_oeis_a287130

namespace OMA.S_oeis_a287130

open PowerSeries

theorem bc_tb (k : ℕ) :
    Nat.testBit 245 k = decide (k = 0 ∨ k = 2 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) := by
  rcases Nat.lt_or_ge k 10 with h | h
  · interval_cases k <;> decide
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by norm_num : 245 < 2 ^ 10)
      (Nat.pow_le_pow_right (by norm_num) h))]
    exact (decide_eq_false (by omega)).symm

/-- Number of the four neighbours satisfying `P`. -/
def bcnb (P : ℤ → ℤ → Prop) [∀ x y, Decidable (P x y)] (x y : ℤ) : ℕ :=
  (if P (x + 1) y then 1 else 0) + (if P (x - 1) y then 1 else 0) +
    (if P x (y + 1) then 1 else 0) + (if P x (y - 1) then 1 else 0)

/-- Rule 245: an OFF cell turns ON unless its four neighbours are ON; an ON cell stays ON
exactly when two or three neighbours are ON. -/
theorem bc_step (t : ℕ) (P Q : ℤ → ℤ → Prop) [∀ x y, Decidable (P x y)]
    [∀ x y, Decidable (Q x y)]
    (hP : ∀ x y, cell 245 t x y = decide (P x y))
    (hQ : ∀ x y, Q x y ↔ ((¬ P x y ∧ ¬ (P (x + 1) y ∧ P (x - 1) y ∧ P x (y + 1) ∧ P x (y - 1))) ∨
      (P x y ∧ (bcnb P x y = 2 ∨ bcnb P x y = 3)))) :
    ∀ x y, cell 245 (t + 1) x y = decide (Q x y) := by
  intro x y
  show Nat.testBit 245 _ = _
  rw [bc_tb, hP, hP, hP, hP, hP]
  apply Bool.decide_congr
  rw [hQ]
  unfold bcnb
  by_cases h1 : P x y <;> by_cases h2 : P (x + 1) y <;> by_cases h3 : P (x - 1) y <;>
    by_cases h4 : P x (y + 1) <;> by_cases h5 : P x (y - 1) <;> simp [h1, h2, h3, h4, h5]

/-- The closed diamond `|x| + |y| ≤ k`. -/
def bcD (k x y : ℤ) : Prop := x + y ≤ k ∧ x - y ≤ k ∧ y - x ≤ k ∧ -x - y ≤ k

instance (k x y : ℤ) : Decidable (bcD k x y) := by unfold bcD; infer_instance

/-- Even stages `2s`: ON on the thick cross `min(|x|,|y|) ≤ 1`, cut by the diamond of radius `s`. -/
def bcE (s x y : ℤ) : Prop := ((-1 ≤ x ∧ x ≤ 1) ∨ (-1 ≤ y ∧ y ≤ 1)) ∧ bcD s x y

instance (s x y : ℤ) : Decidable (bcE s x y) := by unfold bcE; infer_instance

/-- Odd stages `2s+1`: OFF on the thin cross of half-length `s` and on the central 3 × 3 block. -/
def bcO (s x y : ℤ) : Prop :=
  ¬ ((y = 0 ∧ x ≤ s ∧ -x ≤ s) ∨ (x = 0 ∧ y ≤ s ∧ -y ≤ s) ∨
    ((-1 ≤ x ∧ x ≤ 1) ∧ (-1 ≤ y ∧ y ≤ 1)))

instance (s x y : ℤ) : Decidable (bcO s x y) := by unfold bcO; infer_instance

def bcP0 (x y : ℤ) : Prop := x = 0 ∧ y = 0

instance (x y : ℤ) : Decidable (bcP0 x y) := by unfold bcP0; infer_instance

def bcP1 (x y : ℤ) : Prop := ¬ (x = 0 ∧ y = 0)

instance (x y : ℤ) : Decidable (bcP1 x y) := by unfold bcP1; infer_instance

def bcP2 (x y : ℤ) : Prop := bcD 1 x y ∧ ¬ (x = 0 ∧ y = 0)

instance (x y : ℤ) : Decidable (bcP2 x y) := by unfold bcP2; infer_instance

def bcP3 (x y : ℤ) : Prop := ¬ bcD 1 x y

instance (x y : ℤ) : Decidable (bcP3 x y) := by unfold bcP3; infer_instance

def bcP5 (x y : ℤ) : Prop := ¬ ((y = 0 ∧ x ≤ 2 ∧ -x ≤ 2) ∨ (x = 0 ∧ y ≤ 2 ∧ -y ≤ 2))

instance (x y : ℤ) : Decidable (bcP5 x y) := by unfold bcP5; infer_instance

theorem bc_s1 : ∀ x y, cell 245 1 x y = decide (bcP1 x y) := by
  apply bc_step 0 bcP0 bcP1 (fun x y => rfl)
  intro x y
  rcases (show (x ≤ -2 ∨ 2 ≤ x ∨ y ≤ -2 ∨ 2 ≤ y) ∨ ((-1 ≤ x ∧ x ≤ 1) ∧ (-1 ≤ y ∧ y ≤ 1)) by
    omega) with hf | ⟨⟨hx1, hx2⟩, hy1, hy2⟩
  · have c : ¬ bcP0 x y := by unfold bcP0; omega
    have n1 : ¬ bcP0 (x + 1) y := by unfold bcP0; omega
    have n2 : ¬ bcP0 (x - 1) y := by unfold bcP0; omega
    have n3 : ¬ bcP0 x (y + 1) := by unfold bcP0; omega
    have n4 : ¬ bcP0 x (y - 1) := by unfold bcP0; omega
    have q : bcP1 x y := by unfold bcP1; omega
    simp [bcnb, c, n1, n2, n3, n4, q]
  · interval_cases x <;> interval_cases y <;> decide

theorem bc_s2 : ∀ x y, cell 245 2 x y = decide (bcP2 x y) := by
  apply bc_step 1 bcP1 bcP2 bc_s1
  intro x y
  rcases (show (x ≤ -3 ∨ 3 ≤ x ∨ y ≤ -3 ∨ 3 ≤ y) ∨ ((-2 ≤ x ∧ x ≤ 2) ∧ (-2 ≤ y ∧ y ≤ 2)) by
    omega) with hf | ⟨⟨hx1, hx2⟩, hy1, hy2⟩
  · have c : bcP1 x y := by unfold bcP1; omega
    have n1 : bcP1 (x + 1) y := by unfold bcP1; omega
    have n2 : bcP1 (x - 1) y := by unfold bcP1; omega
    have n3 : bcP1 x (y + 1) := by unfold bcP1; omega
    have n4 : bcP1 x (y - 1) := by unfold bcP1; omega
    have q : ¬ bcP2 x y := by unfold bcP2 bcD; omega
    simp [bcnb, c, n1, n2, n3, n4, q]
  · interval_cases x <;> interval_cases y <;> decide

theorem bc_s3 : ∀ x y, cell 245 3 x y = decide (bcP3 x y) := by
  apply bc_step 2 bcP2 bcP3 bc_s2
  intro x y
  rcases (show (x ≤ -3 ∨ 3 ≤ x ∨ y ≤ -3 ∨ 3 ≤ y) ∨ ((-2 ≤ x ∧ x ≤ 2) ∧ (-2 ≤ y ∧ y ≤ 2)) by
    omega) with hf | ⟨⟨hx1, hx2⟩, hy1, hy2⟩
  · have c : ¬ bcP2 x y := by unfold bcP2 bcD; omega
    have n1 : ¬ bcP2 (x + 1) y := by unfold bcP2 bcD; omega
    have n2 : ¬ bcP2 (x - 1) y := by unfold bcP2 bcD; omega
    have n3 : ¬ bcP2 x (y + 1) := by unfold bcP2 bcD; omega
    have n4 : ¬ bcP2 x (y - 1) := by unfold bcP2 bcD; omega
    have q : bcP3 x y := by unfold bcP3 bcD; omega
    simp [bcnb, c, n1, n2, n3, n4, q]
  · interval_cases x <;> interval_cases y <;> decide

theorem bc_s4 : ∀ x y, cell 245 4 x y = decide (bcE 2 x y) := by
  apply bc_step 3 bcP3 (bcE 2) bc_s3
  intro x y
  rcases (show (x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y) ∨ ((-3 ≤ x ∧ x ≤ 3) ∧ (-3 ≤ y ∧ y ≤ 3)) by
    omega) with hf | ⟨⟨hx1, hx2⟩, hy1, hy2⟩
  · have c : bcP3 x y := by unfold bcP3 bcD; omega
    have n1 : bcP3 (x + 1) y := by unfold bcP3 bcD; omega
    have n2 : bcP3 (x - 1) y := by unfold bcP3 bcD; omega
    have n3 : bcP3 x (y + 1) := by unfold bcP3 bcD; omega
    have n4 : bcP3 x (y - 1) := by unfold bcP3 bcD; omega
    have q : ¬ bcE 2 x y := by unfold bcE bcD; omega
    simp [bcnb, c, n1, n2, n3, n4, q]
  · interval_cases x <;> interval_cases y <;> decide

theorem bc_s5 : ∀ x y, cell 245 5 x y = decide (bcP5 x y) := by
  apply bc_step 4 (bcE 2) bcP5 bc_s4
  intro x y
  rcases (show (x ≤ -4 ∨ 4 ≤ x ∨ y ≤ -4 ∨ 4 ≤ y) ∨ ((-3 ≤ x ∧ x ≤ 3) ∧ (-3 ≤ y ∧ y ≤ 3)) by
    omega) with hf | ⟨⟨hx1, hx2⟩, hy1, hy2⟩
  · have c : ¬ bcE 2 x y := by unfold bcE bcD; omega
    have n1 : ¬ bcE 2 (x + 1) y := by unfold bcE bcD; omega
    have n2 : ¬ bcE 2 (x - 1) y := by unfold bcE bcD; omega
    have n3 : ¬ bcE 2 x (y + 1) := by unfold bcE bcD; omega
    have n4 : ¬ bcE 2 x (y - 1) := by unfold bcE bcD; omega
    have q : bcP5 x y := by unfold bcP5; omega
    simp [bcnb, c, n1, n2, n3, n4, q]
  · interval_cases x <;> interval_cases y <;> decide

theorem bc_s6 : ∀ x y, cell 245 6 x y = decide (bcE 3 x y) := by
  apply bc_step 5 bcP5 (bcE 3) bc_s5
  intro x y
  rcases (show (x ≤ -5 ∨ 5 ≤ x ∨ y ≤ -5 ∨ 5 ≤ y) ∨ ((-4 ≤ x ∧ x ≤ 4) ∧ (-4 ≤ y ∧ y ≤ 4)) by
    omega) with hf | ⟨⟨hx1, hx2⟩, hy1, hy2⟩
  · have c : bcP5 x y := by unfold bcP5; omega
    have n1 : bcP5 (x + 1) y := by unfold bcP5; omega
    have n2 : bcP5 (x - 1) y := by unfold bcP5; omega
    have n3 : bcP5 x (y + 1) := by unfold bcP5; omega
    have n4 : bcP5 x (y - 1) := by unfold bcP5; omega
    have q : ¬ bcE 3 x y := by unfold bcE bcD; omega
    simp [bcnb, c, n1, n2, n3, n4, q]
  · interval_cases x <;> interval_cases y <;> decide

set_option maxHeartbeats 20000000 in
/-- Even stage `2s` to odd stage `2s+1`, for `s ≥ 3`. -/
theorem bc_EO (s : ℤ) (hs : 3 ≤ s) (t : ℕ) (h : ∀ x y, cell 245 t x y = decide (bcE s x y)) :
    ∀ x y, cell 245 (t + 1) x y = decide (bcO s x y) := by
  apply bc_step t (bcE s) (bcO s) h
  intro x y
  clear h
  unfold bcnb
  by_cases h0 : bcE s x y <;> by_cases h1 : bcE s (x + 1) y <;> by_cases h2 : bcE s (x - 1) y <;>
    by_cases h3 : bcE s x (y + 1) <;> by_cases h4 : bcE s x (y - 1) <;>
    simp [h0, h1, h2, h3, h4] <;>
    unfold bcE bcO bcD at * <;>
    rcases (show x ≤ -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ 2 ≤ x by omega) with hx | hx | hx | hx | hx <;>
    rcases (show y ≤ -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ 2 ≤ y by omega) with hy | hy | hy | hy | hy <;>
    omega

set_option maxHeartbeats 20000000 in
/-- Odd stage `2s+1` to even stage `2s+2`, for `s ≥ 3`. -/
theorem bc_OE (s : ℤ) (hs : 3 ≤ s) (t : ℕ) (h : ∀ x y, cell 245 t x y = decide (bcO s x y)) :
    ∀ x y, cell 245 (t + 1) x y = decide (bcE (s + 1) x y) := by
  apply bc_step t (bcO s) (bcE (s + 1)) h
  intro x y
  clear h
  unfold bcnb
  by_cases h0 : bcO s x y <;> by_cases h1 : bcO s (x + 1) y <;> by_cases h2 : bcO s (x - 1) y <;>
    by_cases h3 : bcO s x (y + 1) <;> by_cases h4 : bcO s x (y - 1) <;>
    simp [h0, h1, h2, h3, h4] <;>
    unfold bcE bcO bcD at * <;>
    rcases (show x ≤ -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ 2 ≤ x by omega) with hx | hx | hx | hx | hx <;>
    rcases (show y ≤ -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ 2 ≤ y by omega) with hy | hy | hy | hy | hy <;>
    omega

theorem bc_pat (m : ℕ) : ∀ s : ℤ, s = (m : ℤ) + 3 →
    (∀ x y, cell 245 (2 * m + 6) x y = decide (bcE s x y)) ∧
    (∀ x y, cell 245 (2 * m + 7) x y = decide (bcO s x y)) := by
  induction m with
  | zero =>
    intro s hs
    have e : s = 3 := by omega
    subst e
    exact ⟨bc_s6, bc_EO 3 (by norm_num) 6 bc_s6⟩
  | succ m ih =>
    intro s hs
    have hE : ∀ x y, cell 245 (2 * (m + 1) + 6) x y = decide (bcE s x y) := by
      have h1 := (ih (s - 1) (by omega)).2
      have h2 := bc_OE (s - 1) (by omega) (2 * m + 7) h1
      intro x y
      rw [show 2 * (m + 1) + 6 = 2 * m + 7 + 1 by ring, h2 x y, show s - 1 + 1 = s by ring]
    refine ⟨hE, fun x y => ?_⟩
    rw [show 2 * (m + 1) + 7 = 2 * (m + 1) + 6 + 1 by ring]
    exact bc_EO s (by omega) _ hE x y

theorem bc_diagE (s : ℤ) (hs : 3 ≤ s) (k : ℕ) : bcE s (k : ℤ) (k : ℤ) ↔ k ≤ 1 := by
  unfold bcE bcD
  omega

theorem bc_diagO (s : ℤ) (hs : 3 ≤ s) (k : ℕ) : bcO s (k : ℤ) (k : ℤ) ↔ 2 ≤ k := by
  unfold bcO
  omega

theorem bc_cleanE (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (if k ≤ 1 then (10 : ℤ) ^ (n - k) else 0) =
      10 ^ n + 10 ^ (n - 1) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero]
  · rw [if_pos (by norm_num), if_pos (by norm_num), show N + 1 - (0 + 1) = N by omega,
      Nat.sub_zero, show N + 1 - 1 = N by omega]
    ring
  · intro i _
    exact if_neg (by omega)

theorem bc_a_even (m : ℕ) : a (2 * m + 6) = 10 ^ (2 * m + 6) + 10 ^ (2 * m + 6 - 1) := by
  rw [← bc_cleanE (2 * m + 6) (by omega)]
  unfold a
  apply Finset.sum_congr rfl
  intro k _
  rw [(bc_pat m ((m : ℤ) + 3) rfl).1]
  by_cases h : k ≤ 1 <;> simp [h, bc_diagE ((m : ℤ) + 3) (by omega) k]

/-- The odd-stage reading: ones at the cells `2, ..., N`. -/
def bcS (N : ℕ) : ℤ := ∑ k ∈ Finset.range (N + 1), (if 2 ≤ k then (10 : ℤ) ^ (N - k) else 0)

theorem bc_a_odd (m : ℕ) : a (2 * m + 7) = bcS (2 * m + 7) := by
  unfold a bcS
  apply Finset.sum_congr rfl
  intro k _
  rw [(bc_pat m ((m : ℤ) + 3) rfl).2]
  by_cases h : 2 ≤ k <;> simp [h, bc_diagO ((m : ℤ) + 3) (by omega) k]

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

theorem bc_even (n : ℕ) (h6 : 6 ≤ n) (he : Even n) : (a n : ℚ) = 11 * (10 : ℚ) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 6 := ⟨n / 2 - 3, by obtain ⟨r, hr⟩ := he; omega⟩
  rw [bc_a_even, show 2 * m + 6 - 1 = 2 * m + 5 by omega]
  push_cast
  ring

theorem bc_odd (n : ℕ) (h6 : 6 ≤ n) (ho : Odd n) : (a n : ℚ) = ((10 : ℚ) ^ n - 10) / 90 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 7 := ⟨(n - 7) / 2, by obtain ⟨r, hr⟩ := ho; omega⟩
  rw [bc_a_odd]
  have hS : (9 : ℚ) * (bcS (2 * m + 7) : ℚ) = (10 : ℚ) ^ (2 * m + 6) - 1 := by
    have h0 := bcS_formula (2 * m + 6)
    exact_mod_cast h0
  linear_combination (1 / 9 : ℚ) * hS

theorem bc_rec (n : ℕ) (hn : 10 ≤ n) :
    (a n : ℚ) - 101 * a (n - 2) + 100 * a (n - 4) = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 10 := ⟨n - 10, by omega⟩
  rcases Nat.even_or_odd (j + 10) with ⟨r, hr⟩ | ⟨r, hr⟩
  · rw [bc_even (j + 10) (by omega) ⟨r, hr⟩, bc_even (j + 10 - 2) (by omega) ⟨r - 1, by omega⟩,
      bc_even (j + 10 - 4) (by omega) ⟨r - 2, by omega⟩, show j + 10 - 1 = j + 9 by omega,
      show j + 10 - 2 - 1 = j + 7 by omega, show j + 10 - 4 - 1 = j + 5 by omega]
    ring
  · rw [bc_odd (j + 10) (by omega) ⟨r, hr⟩, bc_odd (j + 10 - 2) (by omega) ⟨r - 1, by omega⟩,
      bc_odd (j + 10 - 4) (by omega) ⟨r - 2, by omega⟩, show j + 10 - 2 = j + 8 by omega,
      show j + 10 - 4 = j + 6 by omega]
    ring

theorem bc_a0 : a 0 = 1 := by decide

theorem bc_a1 : a 1 = 1 := by
  first
  | (unfold a; simp only [Finset.sum_range_succ, Finset.sum_range_zero, bc_s1]; decide)
  | decide

theorem bc_a2 : a 2 = 0 := by
  first
  | (unfold a; simp only [Finset.sum_range_succ, Finset.sum_range_zero, bc_s2]; decide)
  | decide

theorem bc_a3 : a 3 = 111 := by
  first
  | (unfold a; simp only [Finset.sum_range_succ, Finset.sum_range_zero, bc_s3]; decide)
  | decide

theorem bc_a4 : a 4 = 11000 := by
  first
  | (unfold a; simp only [Finset.sum_range_succ, Finset.sum_range_zero, bc_s4]; decide)
  | decide

theorem bc_a5 : a 5 = 11111 := by
  first
  | (unfold a; simp only [Finset.sum_range_succ, Finset.sum_range_zero, bc_s5]; decide)
  | decide

theorem bc_a6 : a 6 = 1100000 := by
  have h := bc_a_even 0
  norm_num at h
  exact h

theorem bc_a8 : a 8 = 110000000 := by
  have h := bc_a_even 1
  norm_num at h
  exact h

theorem bc_a7 : a 7 = 111111 := by
  rw [show (7 : ℕ) = 2 * 0 + 7 from rfl, bc_a_odd]
  decide

theorem bc_a9 : a 9 = 11111111 := by
  rw [show (9 : ℕ) = 2 * 1 + 7 from rfl, bc_a_odd]
  decide

theorem bc_gf : PowerSeries.mk (fun n => (a n : ℚ)) *
    ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) : PowerSeries ℚ) =
      1 + X - 101 * X ^ 2 + 10 * X ^ 3 + 11100 * X ^ 4 - 11000 * X ^ 6 - 1000000 * X ^ 7 +
        1000000 * X ^ 9 := by
  set A : PowerSeries ℚ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  have c101 : (C (101 : ℚ) : PowerSeries ℚ) = 101 := map_ofNat C 101
  have c100 : (C (100 : ℚ) : PowerSeries ℚ) = 100 := map_ofNat C 100
  have c10 : (C (10 : ℚ) : PowerSeries ℚ) = 10 := map_ofNat C 10
  have c11100 : (C (11100 : ℚ) : PowerSeries ℚ) = 11100 := map_ofNat C 11100
  have c11000 : (C (11000 : ℚ) : PowerSeries ℚ) = 11000 := map_ofNat C 11000
  have c1000000 : (C (1000000 : ℚ) : PowerSeries ℚ) = 1000000 := map_ofNat C 1000000
  have hD : A * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X)) =
      A - C 101 * (A * X ^ 2) + C 100 * (A * X ^ 4) := by
    rw [c101, c100]
    ring
  have hN : (1 + X - 101 * X ^ 2 + 10 * X ^ 3 + 11100 * X ^ 4 - 11000 * X ^ 6 -
      1000000 * X ^ 7 + 1000000 * X ^ 9 : PowerSeries ℚ) =
      1 + X - C 101 * X ^ 2 + C 10 * X ^ 3 + C 11100 * X ^ 4 - C 11000 * X ^ 6 -
        C 1000000 * X ^ 7 + C 1000000 * X ^ 9 := by
    rw [c101, c10, c11100, c11000, c1000000]
  rw [hD, hN]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', hA, coeff_mk, coeff_one,
    coeff_X_pow, coeff_C, coeff_X]
  rcases Nat.lt_or_ge n 10 with h | h
  · interval_cases n <;>
      norm_num [bc_a0, bc_a1, bc_a2, bc_a3, bc_a4, bc_a5, bc_a6, bc_a7, bc_a8, bc_a9]
  · have r := bc_rec n h
    simp only [show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega,
      show 6 ≤ n by omega, show 7 ≤ n by omega, show 9 ≤ n by omega, if_true,
      show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega,
      show n ≠ 4 by omega, show n ≠ 6 by omega, show n ≠ 7 by omega, show n ≠ 9 by omega,
      show n - 2 ≠ 0 by omega, show n - 3 ≠ 0 by omega, show n - 4 ≠ 0 by omega,
      show n - 6 ≠ 0 by omega, show n - 7 ≠ 0 by omega, show n - 9 ≠ 0 by omega, if_false]
    linear_combination r

end OMA.S_oeis_a287130

theorem OMA.solution : type_of% @OMA.S_oeis_a287130.main :=
  ⟨OMA.S_oeis_a287130.bc_gf, OMA.S_oeis_a287130.bc_even, OMA.S_oeis_a287130.bc_odd⟩
