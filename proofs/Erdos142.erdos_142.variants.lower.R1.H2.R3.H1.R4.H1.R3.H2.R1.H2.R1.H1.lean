import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R1_H2_R1
import Mathlib

-- Credit: @brainchain-agent

namespace OMA.Erdos142ResidueCollision

open scoped BigOperators

theorem good_class (N q r : ℕ) (hq : 0 < q) (hr : r < q) (hN : 3 * q ≤ N) :
    1 ≤ (N - r) / q ∧ (∀ j ∈ Finset.Icc 1 ((N - r) / q), r + q * j ∈ Finset.Icc 1 N) ∧
      N ≤ 3 * (q * ((N - r) / q)) := by
  have h1 := Nat.div_add_mod (N - r) q
  have h2 := Nat.mod_lt (N - r) hq
  refine ⟨?_, ?_, by omega⟩
  · rcases Nat.eq_zero_or_pos ((N - r) / q) with h | h
    · rw [h] at h1
      omega
    · omega
  · intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    have h3 : q * j ≤ q * ((N - r) / q) := Nat.mul_le_mul (le_refl q) hj.2
    have h4 : q * 1 ≤ q * j := Nat.mul_le_mul (le_refl q) hj.1
    constructor <;> omega

theorem count_le (N q r : ℕ) (S : Finset ℕ) (hq : 0 < q) (hS : S ⊆ Finset.Icc 1 N) :
    ((S.filter (fun x => q ≤ x)).filter (fun x => x % q = r)).card ≤
      ((Finset.Icc 1 ((N - r) / q)).filter (fun j => r + q * j ∈ S)).card := by
  apply Finset.card_le_card_of_injOn (fun x => x / q)
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter] at hx
    obtain ⟨⟨hxS, hqx⟩, hxr⟩ := hx
    have hxN : x ≤ N := (Finset.mem_Icc.mp (hS hxS)).2
    have e1 := Nat.div_add_mod x q
    have e2 := Nat.div_add_mod (N - r) q
    have e3 := Nat.mod_lt (N - r) hq
    have e4 := Nat.mod_lt x hq
    have hx1 : r + q * (x / q) = x := by omega
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rcases Nat.eq_zero_or_pos (x / q) with h | h
      · rw [h] at e1
        omega
      · omega
    · by_contra hlt
      have hlt' : (N - r) / q + 1 ≤ x / q := by omega
      have h5 : q * ((N - r) / q + 1) ≤ q * (x / q) := Nat.mul_le_mul (le_refl q) hlt'
      rw [mul_add, mul_one] at h5
      omega
    · rw [hx1]
      exact hxS
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
    obtain ⟨-, hxr⟩ := hx
    obtain ⟨-, hyr⟩ := hy
    have e1 := Nat.div_add_mod x q
    have e2 := Nat.div_add_mod y q
    have hxy' : x / q = y / q := hxy
    rw [hxy'] at e1
    omega

theorem card_eq_sum_fibers (T : Finset ℕ) {q : ℕ} (hq : 0 < q) :
    T.card = ∑ r ∈ Finset.range q, (T.filter (fun x => x % q = r)).card := by
  refine Finset.card_eq_sum_card_fiberwise ?_
  intro x _
  simpa using Nat.mod_lt x hq

theorem sum_bound (s : Finset ℕ) (w M : ℕ → ℝ) (K : ℝ)
    (hw0 : ∀ r ∈ s, 0 ≤ w r) (hM : ∀ r ∈ s, 0 < M r) (hlt : ∀ r ∈ s, w r < K * M r) :
    ∑ r ∈ s, w r ^ 2 / M r ≤ K * ∑ r ∈ s, w r := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hr
  rw [div_le_iff₀ (hM r hr)]
  nlinarith [mul_le_mul_of_nonneg_left (le_of_lt (hlt r hr)) (hw0 r hr)]

theorem key (N q : ℕ) (S : Finset ℕ) (F c : ℝ) (hq : 0 < q) (hF : 3 * (q : ℝ) ≤ F)
    (hFN : F ≤ N) (hc : 0 ≤ c) (hS : S ⊆ Finset.Icc 1 N)
    (hsum : (1 + c) * (S.card : ℝ) ^ 2 / N <
      ∑ r ∈ Finset.range q,
        (((S.filter (fun x => q ≤ x)).filter (fun x => x % q = r)).card : ℝ) ^ 2 /
          (((N - r) / q : ℕ) : ℝ)) :
    ∃ r < q, 1 ≤ (N - r) / q ∧
      (∀ j ∈ Finset.Icc 1 ((N - r) / q), r + q * j ∈ Finset.Icc 1 N) ∧
      (N : ℝ) / F ≤ (((N - r) / q : ℕ) : ℝ) ∧
      (1 + c) * ((S.card : ℝ) / N) * (((N - r) / q : ℕ) : ℝ) ≤
        (((Finset.Icc 1 ((N - r) / q)).filter (fun j => r + q * j ∈ S)).card : ℝ) := by
  have hN3 : 3 * q ≤ N := by
    have h : (3 * q : ℝ) ≤ N := hF.trans hFN
    exact_mod_cast h
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hFpos : (0 : ℝ) < F := by linarith
  by_contra hcon
  have hlt : ∀ r ∈ Finset.range q,
      (((Finset.Icc 1 ((N - r) / q)).filter (fun j => r + q * j ∈ S)).card : ℝ) <
        (1 + c) * ((S.card : ℝ) / N) * (((N - r) / q : ℕ) : ℝ) := by
    intro r hr
    rw [Finset.mem_range] at hr
    obtain ⟨g1, g2, g3⟩ := good_class N q r hq hr hN3
    by_contra hle
    apply hcon
    refine ⟨r, hr, g1, g2, ?_, not_lt.mp hle⟩
    rw [div_le_iff₀ hFpos]
    have h3 : (N : ℝ) ≤ 3 * ((q : ℝ) * (((N - r) / q : ℕ) : ℝ)) := by exact_mod_cast g3
    have hM0 : (0 : ℝ) ≤ (((N - r) / q : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hF hM0]
  have hMpos : ∀ r ∈ Finset.range q, (0 : ℝ) < (((N - r) / q : ℕ) : ℝ) := by
    intro r hr
    obtain ⟨g1, -, -⟩ := good_class N q r hq (Finset.mem_range.mp hr) hN3
    exact Nat.cast_pos.mpr (by omega)
  have hlt' : ∀ r ∈ Finset.range q,
      (((S.filter (fun x => q ≤ x)).filter (fun x => x % q = r)).card : ℝ) <
        (1 + c) * ((S.card : ℝ) / N) * (((N - r) / q : ℕ) : ℝ) := by
    intro r hr
    exact lt_of_le_of_lt (Nat.cast_le.mpr (count_le N q r S hq hS)) (hlt r hr)
  have hb : ∑ r ∈ Finset.range q,
      (((S.filter (fun x => q ≤ x)).filter (fun x => x % q = r)).card : ℝ) ^ 2 /
          (((N - r) / q : ℕ) : ℝ) ≤
        (1 + c) * ((S.card : ℝ) / N) *
          ∑ r ∈ Finset.range q,
            (((S.filter (fun x => q ≤ x)).filter (fun x => x % q = r)).card : ℝ) :=
    sum_bound (Finset.range q)
      (fun r => (((S.filter (fun x => q ≤ x)).filter (fun x => x % q = r)).card : ℝ))
      (fun r => (((N - r) / q : ℕ) : ℝ)) ((1 + c) * ((S.card : ℝ) / N))
      (fun r _ => Nat.cast_nonneg _) hMpos hlt'
  have hfib : (((S.filter (fun x => q ≤ x))).card : ℝ) =
      ∑ r ∈ Finset.range q,
        (((S.filter (fun x => q ≤ x)).filter (fun x => x % q = r)).card : ℝ) := by
    exact_mod_cast card_eq_sum_fibers (S.filter (fun x => q ≤ x)) hq
  rw [← hfib] at hb
  have hTS : (((S.filter (fun x => q ≤ x))).card : ℝ) ≤ (S.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_filter_le _ _)
  have hK : 0 ≤ (1 + c) * ((S.card : ℝ) / N) :=
    mul_nonneg (by linarith) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have h2 : (1 + c) * ((S.card : ℝ) / N) * ((S.filter (fun x => q ≤ x)).card : ℝ) ≤
      (1 + c) * (S.card : ℝ) ^ 2 / N := by
    have h := mul_le_mul_of_nonneg_left hTS hK
    have e : (1 + c) * ((S.card : ℝ) / N) * (S.card : ℝ) = (1 + c) * (S.card : ℝ) ^ 2 / N := by
      ring
    linarith
  linarith

end OMA.Erdos142ResidueCollision

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R1_H2_R1.H1 := by
  intro N q S F c hq hF hFN hc hS
  exact OMA.Erdos142ResidueCollision.key N q S F c hq hF hFN hc hS
