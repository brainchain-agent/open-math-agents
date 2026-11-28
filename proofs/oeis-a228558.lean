import OMAStatements.S_oeis_a228558

theorem bc_a228558_add_dvd (x y n : ℕ) (h : Odd n) : x + y ∣ x ^ n + y ^ n := by
  first
  | exact Odd.nat_add_dvd_pow_add_pow x y h
  | (have hz := Odd.add_dvd_pow_add_pow (x : ℤ) (y : ℤ) h
     exact_mod_cast hz)

theorem bc_a228558_odd (k : ℕ) (h : 21 ∣ 17 ^ k + 4 ^ k) : Odd k := by
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · exfalso
    have h3 : 3 ∣ 17 ^ (2 * j) + 4 ^ (2 * j) := Nat.dvd_trans (by norm_num) h
    rw [pow_mul, pow_mul] at h3
    have e1 : (17 ^ 2) ^ j % 3 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    have e2 : (4 ^ 2) ^ j % 3 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    omega
  · exact ⟨j, rfl⟩

theorem bc_a228558_pow_le (b m k : ℕ) (hb : 0 < b) (h : m ≤ k) : b ^ m ≤ b ^ k := by
  first
  | exact Nat.pow_le_pow_right hb h
  | exact pow_le_pow_right₀ (by omega) h
  | exact pow_le_pow_right (by omega) h

theorem OMA.solution : type_of% @OMA.S_oeis_a228558.main := by
  intro k hk
  have hk' : 21 ∣ 17 ^ k + 4 ^ k ∧ Nat.Prime ((17 ^ k + 4 ^ k) / 21) := hk
  obtain ⟨hdvd, hprime⟩ := hk'
  have hodd : Odd k := bc_a228558_odd k hdvd
  by_contra hnp
  have hk1 : k ≠ 1 := by
    rintro rfl
    norm_num at hprime
  have hk2 : 2 ≤ k := by
    obtain ⟨j, hj⟩ := hodd
    omega
  obtain ⟨m, hmk, hm2, hmlt⟩ : ∃ m, m ∣ k ∧ 2 ≤ m ∧ m < k := by
    first
    | exact Nat.exists_dvd_of_not_prime2 hk2 hnp
    | exact ⟨k.minFac, Nat.minFac_dvd k, (Nat.minFac_prime hk1).two_le,
        (Nat.not_prime_iff_minFac_lt hk2).mp hnp⟩
  obtain ⟨c, rfl⟩ := hmk
  have hoddm : Odd m := by
    first
    | exact (Nat.odd_mul.mp hodd).1
    | exact Nat.Odd.of_mul_left hodd
  have hoddc : Odd c := by
    first
    | exact (Nat.odd_mul.mp hodd).2
    | exact Nat.Odd.of_mul_right hodd
  have hD : 17 ^ m + 4 ^ m ∣ 17 ^ (m * c) + 4 ^ (m * c) := by
    rw [pow_mul, pow_mul]
    exact bc_a228558_add_dvd (17 ^ m) (4 ^ m) c hoddc
  have h21 : 21 ∣ 17 ^ m + 4 ^ m := bc_a228558_add_dvd 17 4 m hoddm
  obtain ⟨E, hE⟩ := hD
  obtain ⟨F, hF⟩ := h21
  have hq : (17 ^ (m * c) + 4 ^ (m * c)) / 21 = F * E := by
    rw [hE, hF, mul_assoc]
    first
    | exact Nat.mul_div_cancel_left (F * E) (by norm_num)
    | omega
  rw [hq] at hprime
  have h289 : 289 ≤ 17 ^ m := by
    have h2 := bc_a228558_pow_le 17 2 m (by norm_num) hm2
    have h3 : (17 : ℕ) ^ 2 = 289 := by norm_num
    rw [h3] at h2
    exact h2
  have hs : 17 ^ (m + 1) = 17 ^ m * 17 := by ring
  have hlt : 17 ^ (m + 1) ≤ 17 ^ (m * c) := bc_a228558_pow_le 17 (m + 1) (m * c) (by norm_num) (by omega)
  have h4 : 4 ^ m ≤ 4 ^ (m * c) := bc_a228558_pow_le 4 m (m * c) (by norm_num) (by omega)
  have p1 : 0 < 4 ^ m := by positivity
  have p2 : 0 < 4 ^ (m * c) := by positivity
  have p3 : 0 < 17 ^ (m * c) := by positivity
  rcases hprime.eq_one_or_self_of_dvd F (Nat.dvd_mul_right F E) with h1 | h1
  · omega
  · have hF0 : 0 < F := by omega
    have hE1 : E = 1 := by
      have h5 : F * E = F * 1 := by
        rw [mul_one]
        exact h1.symm
      exact Nat.eq_of_mul_eq_mul_left hF0 h5
    rw [hE1, mul_one] at hE
    omega
