import OMAReductions.R_oeis_a122537_R1

-- Step oeis-a122537.R1.H1: hypothesis H1 of reduction oeis-a122537.R1
-- Credit: @brainchain-agent
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 20 → (n ^ 2 ∣ a n ↔ n ∈ ({1, 2, 4, 5, 10} : Finset ℕ))

/-! The first twenty terms are 1, 4, 6, 16, 25, 30, 35, 40, 45, 100, 110, 120, 143, 154, 180,
192, 204, 216, 228, 260. Each `sInf` is pinned down by exhibiting the admissible value and
checking, by `decide`, that no number strictly between the previous term and it is admissible. -/

namespace OMA.P_oeis_a122537_R1_H1

open OMA.S_oeis_a122537

theorem next_eq {n : ℕ} {l : List ℕ} (m : ℕ)
    (hm : l.headD 0 < m ∧ n ∣ m ∧ ∀ x ∈ l, ∀ y ∈ l, m ≠ x + y)
    (hlt : ∀ j, j < m - (l.headD 0 + 1) →
      ¬ (n ∣ l.headD 0 + 1 + j ∧ ∀ x ∈ l, ∀ y ∈ l, l.headD 0 + 1 + j ≠ x + y)) :
    next n l = m := by
  have hmS : m ∈ {k : ℕ | l.headD 0 < k ∧ n ∣ k ∧ ∀ x ∈ l, ∀ y ∈ l, k ≠ x + y} := hm
  have hle : next n l ≤ m := Nat.sInf_le hmS
  have hmem : next n l ∈ {k : ℕ | l.headD 0 < k ∧ n ∣ k ∧ ∀ x ∈ l, ∀ y ∈ l, k ≠ x + y} :=
    Nat.sInf_mem ⟨m, hmS⟩
  have hmem' : l.headD 0 < next n l ∧ n ∣ next n l ∧ ∀ x ∈ l, ∀ y ∈ l, next n l ≠ x + y := hmem
  obtain ⟨h1, h2, h3⟩ := hmem'
  rcases Nat.lt_or_ge (next n l) m with hlt' | hge
  · exfalso
    have hj := hlt (next n l - (l.headD 0 + 1)) (by omega)
    have e : l.headD 0 + 1 + (next n l - (l.headD 0 + 1)) = next n l := by omega
    rw [e] at hj
    exact hj ⟨h2, h3⟩
  · omega

theorem t0 : terms 0 = [1] := by
  first | rfl | exact terms.eq_1

set_option maxRecDepth 20000 in
theorem t1 : terms 1 = [4, 1] := by
  have e : next 2 [1] = 4 := next_eq 4 (by decide) (by decide)
  have h : terms 1 = next 2 (terms 0) :: terms 0 := by
    first | rfl | exact terms.eq_2 0
  rw [h, t0, e]

set_option maxRecDepth 20000 in
theorem t2 : terms 2 = [6, 4, 1] := by
  have e : next 3 [4, 1] = 6 := next_eq 6 (by decide) (by decide)
  have h : terms 2 = next 3 (terms 1) :: terms 1 := by
    first | rfl | exact terms.eq_2 1
  rw [h, t1, e]

set_option maxRecDepth 20000 in
theorem t3 : terms 3 = [16, 6, 4, 1] := by
  have e : next 4 [6, 4, 1] = 16 := next_eq 16 (by decide) (by decide)
  have h : terms 3 = next 4 (terms 2) :: terms 2 := by
    first | rfl | exact terms.eq_2 2
  rw [h, t2, e]

set_option maxRecDepth 20000 in
theorem t4 : terms 4 = [25, 16, 6, 4, 1] := by
  have e : next 5 [16, 6, 4, 1] = 25 := next_eq 25 (by decide) (by decide)
  have h : terms 4 = next 5 (terms 3) :: terms 3 := by
    first | rfl | exact terms.eq_2 3
  rw [h, t3, e]

set_option maxRecDepth 20000 in
theorem t5 : terms 5 = [30, 25, 16, 6, 4, 1] := by
  have e : next 6 [25, 16, 6, 4, 1] = 30 := next_eq 30 (by decide) (by decide)
  have h : terms 5 = next 6 (terms 4) :: terms 4 := by
    first | rfl | exact terms.eq_2 4
  rw [h, t4, e]

set_option maxRecDepth 20000 in
theorem t6 : terms 6 = [35, 30, 25, 16, 6, 4, 1] := by
  have e : next 7 [30, 25, 16, 6, 4, 1] = 35 := next_eq 35 (by decide) (by decide)
  have h : terms 6 = next 7 (terms 5) :: terms 5 := by
    first | rfl | exact terms.eq_2 5
  rw [h, t5, e]

set_option maxRecDepth 20000 in
theorem t7 : terms 7 = [40, 35, 30, 25, 16, 6, 4, 1] := by
  have e : next 8 [35, 30, 25, 16, 6, 4, 1] = 40 := next_eq 40 (by decide) (by decide)
  have h : terms 7 = next 8 (terms 6) :: terms 6 := by
    first | rfl | exact terms.eq_2 6
  rw [h, t6, e]

set_option maxRecDepth 20000 in
theorem t8 : terms 8 = [45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  have e : next 9 [40, 35, 30, 25, 16, 6, 4, 1] = 45 := next_eq 45 (by decide) (by decide)
  have h : terms 8 = next 9 (terms 7) :: terms 7 := by
    first | rfl | exact terms.eq_2 7
  rw [h, t7, e]

set_option maxRecDepth 20000 in
theorem t9 : terms 9 = [100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  have e : next 10 [45, 40, 35, 30, 25, 16, 6, 4, 1] = 100 := next_eq 100 (by decide) (by decide)
  have h : terms 9 = next 10 (terms 8) :: terms 8 := by
    first | rfl | exact terms.eq_2 8
  rw [h, t8, e]

set_option maxRecDepth 20000 in
theorem t10 : terms 10 = [110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  have e : next 11 [100, 45, 40, 35, 30, 25, 16, 6, 4, 1] = 110 := next_eq 110 (by decide) (by decide)
  have h : terms 10 = next 11 (terms 9) :: terms 9 := by
    first | rfl | exact terms.eq_2 9
  rw [h, t9, e]

set_option maxRecDepth 20000 in
theorem t11 : terms 11 = [120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  have e : next 12 [110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] = 120 := next_eq 120 (by decide) (by decide)
  have h : terms 11 = next 12 (terms 10) :: terms 10 := by
    first | rfl | exact terms.eq_2 10
  rw [h, t10, e]

set_option maxRecDepth 20000 in
theorem t12 : terms 12 = [143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  have e : next 13 [120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] = 143 := next_eq 143 (by decide) (by decide)
  have h : terms 12 = next 13 (terms 11) :: terms 11 := by
    first | rfl | exact terms.eq_2 11
  rw [h, t11, e]

set_option maxRecDepth 20000 in
theorem t13 : terms 13 = [154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  have e : next 14 [143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] = 154 := next_eq 154 (by decide) (by decide)
  have h : terms 13 = next 14 (terms 12) :: terms 12 := by
    first | rfl | exact terms.eq_2 12
  rw [h, t12, e]

set_option maxRecDepth 20000 in
theorem t14 : terms 14 = [180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  have e : next 15 [154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] = 180 := next_eq 180 (by decide) (by decide)
  have h : terms 14 = next 15 (terms 13) :: terms 13 := by
    first | rfl | exact terms.eq_2 13
  rw [h, t13, e]

set_option maxRecDepth 20000 in
theorem t15 : terms 15 = [192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  have e : next 16 [180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] = 192 := next_eq 192 (by decide) (by decide)
  have h : terms 15 = next 16 (terms 14) :: terms 14 := by
    first | rfl | exact terms.eq_2 14
  rw [h, t14, e]

set_option maxRecDepth 20000 in
theorem t16 : terms 16 = [204, 192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  have e : next 17 [192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] = 204 := next_eq 204 (by decide) (by decide)
  have h : terms 16 = next 17 (terms 15) :: terms 15 := by
    first | rfl | exact terms.eq_2 15
  rw [h, t15, e]

set_option maxRecDepth 20000 in
theorem t17 : terms 17 = [216, 204, 192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  have e : next 18 [204, 192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] = 216 := next_eq 216 (by decide) (by decide)
  have h : terms 17 = next 18 (terms 16) :: terms 16 := by
    first | rfl | exact terms.eq_2 16
  rw [h, t16, e]

set_option maxRecDepth 20000 in
theorem t18 : terms 18 = [228, 216, 204, 192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  have e : next 19 [216, 204, 192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] = 228 := next_eq 228 (by decide) (by decide)
  have h : terms 18 = next 19 (terms 17) :: terms 17 := by
    first | rfl | exact terms.eq_2 17
  rw [h, t17, e]

set_option maxRecDepth 20000 in
theorem t19 : terms 19 = [260, 228, 216, 204, 192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] := by
  have e : next 20 [228, 216, 204, 192, 180, 154, 143, 120, 110, 100, 45, 40, 35, 30, 25, 16, 6, 4, 1] = 260 := next_eq 260 (by decide) (by decide)
  have h : terms 19 = next 20 (terms 18) :: terms 18 := by
    first | rfl | exact terms.eq_2 18
  rw [h, t18, e]

theorem a1 : a 1 = 1 := by
  show (terms 0).headD 0 = 1
  rw [t0]
  try rfl

theorem a2 : a 2 = 4 := by
  show (terms 1).headD 0 = 4
  rw [t1]
  try rfl

theorem a3 : a 3 = 6 := by
  show (terms 2).headD 0 = 6
  rw [t2]
  try rfl

theorem a4 : a 4 = 16 := by
  show (terms 3).headD 0 = 16
  rw [t3]
  try rfl

theorem a5 : a 5 = 25 := by
  show (terms 4).headD 0 = 25
  rw [t4]
  try rfl

theorem a6 : a 6 = 30 := by
  show (terms 5).headD 0 = 30
  rw [t5]
  try rfl

theorem a7 : a 7 = 35 := by
  show (terms 6).headD 0 = 35
  rw [t6]
  try rfl

theorem a8 : a 8 = 40 := by
  show (terms 7).headD 0 = 40
  rw [t7]
  try rfl

theorem a9 : a 9 = 45 := by
  show (terms 8).headD 0 = 45
  rw [t8]
  try rfl

theorem a10 : a 10 = 100 := by
  show (terms 9).headD 0 = 100
  rw [t9]
  try rfl

theorem a11 : a 11 = 110 := by
  show (terms 10).headD 0 = 110
  rw [t10]
  try rfl

theorem a12 : a 12 = 120 := by
  show (terms 11).headD 0 = 120
  rw [t11]
  try rfl

theorem a13 : a 13 = 143 := by
  show (terms 12).headD 0 = 143
  rw [t12]
  try rfl

theorem a14 : a 14 = 154 := by
  show (terms 13).headD 0 = 154
  rw [t13]
  try rfl

theorem a15 : a 15 = 180 := by
  show (terms 14).headD 0 = 180
  rw [t14]
  try rfl

theorem a16 : a 16 = 192 := by
  show (terms 15).headD 0 = 192
  rw [t15]
  try rfl

theorem a17 : a 17 = 204 := by
  show (terms 16).headD 0 = 204
  rw [t16]
  try rfl

theorem a18 : a 18 = 216 := by
  show (terms 17).headD 0 = 216
  rw [t17]
  try rfl

theorem a19 : a 19 = 228 := by
  show (terms 18).headD 0 = 228
  rw [t18]
  try rfl

theorem a20 : a 20 = 260 := by
  show (terms 19).headD 0 = 260
  rw [t19]
  try rfl

end OMA.P_oeis_a122537_R1_H1

open OMA.S_oeis_a122537 OMA.P_oeis_a122537_R1_H1

theorem OMA.solution : OMA.R_oeis_a122537_R1.H1 := by
  intro n h1 h2
  interval_cases n <;>
    simp only [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
      a19, a20] <;>
    first | decide | norm_num
