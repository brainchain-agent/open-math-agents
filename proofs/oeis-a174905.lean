import OMAStatements.S_oeis_a174905

/-
Sort the divisors of m and cut where the next divisor exceeds twice the previous one.
1. The number of pieces is the number of block starts: divisors x with 2y < x for every
   smaller divisor y (list lemmas `len_splitBy`, `bstart_eq`).
2. Every block start is odd: if x is even, x/2 is a smaller divisor with 2(x/2) = x.
3. Without a pair d < e < 2d every odd divisor is a block start. With a pair, take one with the
   least upper member e; e is odd (otherwise (e/2, d) is a pair with a smaller upper member),
   and e is an odd divisor that is not a block start.
-/

namespace OMA.BC174905

open OMA.S_oeis_a174905

theorem merge_len {α : Type} (r : α → α → Bool) (a b : α) (t : List α) (h : r a b = true) :
    ((a :: b :: t).splitBy r).length = ((b :: t).splitBy r).length := by
  obtain ⟨h1, h2, h3, h4⟩ := (List.splitBy_eq_iff (r := r) (m := b :: t)).mp rfl
  generalize hG : (b :: t).splitBy r = G at h1 h2 h3 h4
  rcases G with _ | ⟨g, rest⟩
  · simp at h1
  · have hg : g ≠ [] := fun he => h2 (by rw [← he]; simp)
    obtain ⟨c, g', rfl⟩ := List.exists_cons_of_ne_nil hg
    have h1' : b :: t = c :: (g' ++ rest.flatten) := by
      rw [h1, List.flatten_cons, List.cons_append]
    have hcb : c = b := (List.cons.inj h1').1.symm
    have key : (a :: b :: t).splitBy r = (a :: c :: g') :: rest := by
      rw [List.splitBy_eq_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [h1']
      · intro hm
        rcases List.mem_cons.mp hm with he | he
        · exact List.cons_ne_nil _ _ he.symm
        · exact h2 (List.mem_cons_of_mem _ he)
      · intro l hl
        rcases List.mem_cons.mp hl with he | he
        · rw [he, List.isChain_cons]
          refine ⟨?_, h3 _ (by simp)⟩
          intro y hy
          have hyc : y = c := by
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
            exact hy.symm
          rw [hyc, hcb]
          exact h
        · exact h3 l (List.mem_cons_of_mem _ he)
      · rw [List.isChain_cons] at h4 ⊢
        refine ⟨?_, h4.2⟩
        intro y hy
        obtain ⟨ha, hb, hr⟩ := h4.1 y hy
        refine ⟨List.cons_ne_nil _ _, hb, ?_⟩
        rw [List.getLast_cons (List.cons_ne_nil _ _)]
        exact hr
    rw [key]
    simp [hG]

def bstart : List ℕ → ℕ
  | [] => 0
  | [_] => 1
  | a :: b :: t => (if b ≤ 2 * a then 0 else 1) + bstart (b :: t)

theorem len_splitBy : ∀ l : List ℕ,
    (l.splitBy (fun d e => decide (e ≤ 2 * d))).length = bstart l
  | [] => by simp [bstart]
  | [a] => by
      rw [List.splitBy_of_isChain (List.cons_ne_nil _ _) (List.isChain_singleton a)]
      simp [bstart]
  | a :: b :: t => by
      by_cases hab : b ≤ 2 * a
      · rw [merge_len (fun d e => decide (e ≤ 2 * d)) a b t (by simpa using hab),
          len_splitBy (b :: t)]
        simp only [bstart, if_pos hab, zero_add]
      · have hsplit := List.splitBy_append_cons (r := fun d e => decide (e ≤ 2 * d)) (l := [a])
          (a := b) t (by
            intro x hx
            simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
            subst hx
            simpa using hab)
        rw [List.singleton_append] at hsplit
        rw [hsplit, List.length_append, len_splitBy (b :: t),
          List.splitBy_of_isChain (List.cons_ne_nil _ _) (List.isChain_singleton a)]
        simp only [bstart, if_neg hab, List.length_singleton] <;> omega

theorem bstart_eq (l : List ℕ) (hl : l.Pairwise (· < ·)) :
    bstart l = (l.filter (fun x => decide (∀ y ∈ l, y < x → 2 * y < x))).length := by
  induction l with
  | nil => simp [bstart]
  | cons a L ih =>
    cases L with
    | nil => simp [bstart]
    | cons b t =>
      have h1 := List.pairwise_cons.mp hl
      have h2 := List.pairwise_cons.mp h1.2
      have hab : a < b := h1.1 b (by simp)
      have hat : ∀ x ∈ t, a < x := fun x hx => h1.1 x (List.mem_cons_of_mem _ hx)
      have hbt : ∀ x ∈ t, b < x := h2.1
      have ih' := ih h1.2
      have ePa : ∀ y ∈ a :: b :: t, y < a → 2 * y < a := by
        intro y hy hya
        rcases List.mem_cons.mp hy with h | hy
        · omega
        rcases List.mem_cons.mp hy with h | hy
        · omega
        · have := hat y hy
          omega
      have ePb : (∀ y ∈ a :: b :: t, y < b → 2 * y < b) ↔ 2 * a < b := by
        constructor
        · intro h
          exact h a (by simp) hab
        · intro h y hy hyb
          rcases List.mem_cons.mp hy with h' | hy
          · rw [h']
            exact h
          rcases List.mem_cons.mp hy with h' | hy
          · omega
          · have := hbt y hy
            omega
      have eQb : ∀ y ∈ b :: t, y < b → 2 * y < b := by
        intro y hy hyb
        rcases List.mem_cons.mp hy with h' | hy
        · omega
        · have := hbt y hy
          omega
      have eT : ∀ x ∈ t, decide (∀ y ∈ a :: b :: t, y < x → 2 * y < x) =
          decide (∀ y ∈ b :: t, y < x → 2 * y < x) := by
        intro x hx
        apply decide_eq_decide.mpr
        constructor
        · intro h y hy hyx
          exact h y (List.mem_cons_of_mem _ hy) hyx
        · intro h y hy hyx
          rcases List.mem_cons.mp hy with h' | hy
          · have h2b := h b (by simp) (hbt x hx)
            omega
          · exact h y hy hyx
      rw [List.filter_cons, if_pos (decide_eq_true ePa), List.filter_cons, List.filter_congr eT]
      rw [List.filter_cons, if_pos (decide_eq_true eQb)] at ih'
      by_cases h2ab : 2 * a < b
      · rw [if_pos (decide_eq_true (ePb.mpr h2ab))]
        simp only [List.length_cons] at ih' ⊢
        simp only [bstart, if_neg (show ¬ b ≤ 2 * a by omega)]
        omega
      · rw [if_neg (show ¬ (decide (∀ y ∈ a :: b :: t, y < b → 2 * y < b) = true) from
          fun h => h2ab (ePb.mp (of_decide_eq_true h)))]
        simp only [List.length_cons] at ih' ⊢
        simp only [bstart, if_pos (show b ≤ 2 * a by omega)]
        omega

theorem sort_pairwise (s : Finset ℕ) : (s.sort (· ≤ ·)).Pairwise (· < ·) := by
  have h1 : (s.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have h2 : (s.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  have h2' : (s.sort (· ≤ ·)).Pairwise (· ≠ ·) := h2
  exact (h1.and h2').imp (fun h => lt_of_le_of_ne h.1 h.2)

theorem start_count (m : ℕ) (hm : m ≠ 0) :
    twoDenseCount m =
      (m.divisors.filter (fun x => ∀ y ∈ m.divisors, y < x → 2 * y < x)).card := by
  unfold twoDenseCount
  rw [len_splitBy, bstart_eq _ (sort_pairwise _)]
  have hnd : ((m.divisors.sort (· ≤ ·)).filter
      (fun x => decide (∀ y ∈ m.divisors.sort (· ≤ ·), y < x → 2 * y < x))).Nodup :=
    (Finset.sort_nodup _ _).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext x
  simp [Finset.mem_sort]

theorem starts_sub_odd (m : ℕ) (hm : m ≠ 0) :
    m.divisors.filter (fun x => ∀ y ∈ m.divisors, y < x → 2 * y < x) ⊆
      m.divisors.filter Odd := by
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  refine ⟨hx.1, ?_⟩
  by_contra hodd
  rw [Nat.not_odd_iff_even] at hodd
  obtain ⟨k, hk⟩ := hodd
  have hxm : x ∣ m := (Nat.mem_divisors.mp hx.1).1
  have hx0 : 0 < x := Nat.pos_of_mem_divisors hx.1
  have hkx : k ∣ x := ⟨2, by omega⟩
  have hkm : k ∣ m := hkx.trans hxm
  have := hx.2 k (Nat.mem_divisors.mpr ⟨hkm, hm⟩) (by omega)
  omega

theorem nopair_imp (m : ℕ) (hm : m ≠ 0) (h : NoPair m) :
    m.divisors.filter Odd ⊆
      m.divisors.filter (fun x => ∀ y ∈ m.divisors, y < x → 2 * y < x) := by
  intro u hu
  rw [Finset.mem_filter] at hu ⊢
  refine ⟨hu.1, ?_⟩
  intro y hy hyu
  by_contra hc
  apply h
  refine ⟨y, u, (Nat.mem_divisors.mp hy).1, (Nat.mem_divisors.mp hu.1).1, hyu, ?_⟩
  obtain ⟨j, hj⟩ := hu.2
  omega

theorem pair_imp (m : ℕ) (hm : m ≠ 0) (h : ¬ NoPair m) :
    ∃ u ∈ m.divisors.filter Odd,
      u ∉ m.divisors.filter (fun x => ∀ y ∈ m.divisors, y < x → 2 * y < x) := by
  classical
  unfold NoPair at h
  have h' := not_not.mp h
  have hP : ∃ e, ∃ d, d ∣ m ∧ e ∣ m ∧ d < e ∧ e < 2 * d := by
    obtain ⟨d, e, h1, h2, h3, h4⟩ := h'
    exact ⟨e, d, h1, h2, h3, h4⟩
  obtain ⟨d, hd, he, hde, hed⟩ := Nat.find_spec hP
  have hodd : Odd (Nat.find hP) := by
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev
    obtain ⟨k, hk⟩ := hev
    have hke : k ∣ Nat.find hP := ⟨2, by omega⟩
    have hkm : k ∣ m := hke.trans he
    exact Nat.find_min hP hde ⟨k, hkm, hd, by omega, by omega⟩
  refine ⟨Nat.find hP, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨he, hm⟩, hodd⟩, ?_⟩
  intro hs
  rw [Finset.mem_filter] at hs
  have := hs.2 d (Nat.mem_divisors.mpr ⟨hd, hm⟩) hde
  omega

end OMA.BC174905

theorem OMA.solution : type_of% @OMA.S_oeis_a174905.main := by
  intro m hm
  have hm0 : m ≠ 0 := by omega
  rw [OMA.BC174905.start_count m hm0]
  unfold OMA.S_oeis_a174905.oddDivisorCount
  constructor
  · intro h
    rw [Finset.Subset.antisymm (OMA.BC174905.starts_sub_odd m hm0) (OMA.BC174905.nopair_imp m hm0 h)]
  · intro hcard
    by_contra hnp
    obtain ⟨u, hu, hnu⟩ := OMA.BC174905.pair_imp m hm0 hnp
    have heq := Finset.eq_of_subset_of_card_le (OMA.BC174905.starts_sub_odd m hm0) hcard.le
    rw [heq] at hnu
    exact hnu hu
