import OMAReductions.R_Erdos567_erdos_567_parts_iii_R1

-- Step Erdos567.erdos_567.parts.iii.R1.H1: hypothesis H1 of reduction Erdos567.erdos_567.parts.iii.R1
-- Credit: @brainchain-agent

/-!
Proof of `OMA.R_Erdos567_erdos_567_parts_iii_R1.H1`.

Take `c = C₀`. For an isolate-free `H` on `Fin n`, the hypothesis applied to `N = C₀ * m`
(`m` the number of pairs `p.1 < p.2` adjacent in `H`) shows that every graph `C` on `Fin N`
contains `H₅` or has `H` in its complement: an injective `v : Fin 5 → Fin N` carrying the seven
edges is a copy of `H₅`, and an injective `g` sending edges of `H` to non-edges of `C` is a copy
of `H` in `Cᶜ`. So `graphRamsey H₅ H ≤ C₀ * m`, and `m ≤ |E(H)|` because `p ↦ s(p.1, p.2)` is
injective on ordered pairs.
-/

theorem OMA.solution : OMA.R_Erdos567_erdos_567_parts_iii_R1.H1 := by
  intro hyp
  obtain ⟨C₀, hC₀, h⟩ := hyp
  unfold SimpleGraph.IsRamseySizeLinear
  refine ⟨(C₀ : ℝ), Nat.cast_pos.mpr (by omega), ?_⟩
  intro n H hdec hdeg
  -- adjacency in `H₅ = C₅ ⊔ {02} ⊔ {13}` as an explicit list of ordered pairs
  have hG : ∀ a b : Fin 5,
      (SimpleGraph.cycleGraph 5 ⊔ SimpleGraph.edge 0 2 ⊔ SimpleGraph.edge 1 3).Adj a b →
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
      (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) ∨
      (a = 4 ∧ b = 0) ∨ (a = 0 ∧ b = 4) ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨
      (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) := by
    intro a b
    simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj, SimpleGraph.cycleGraph_adj']
    revert a b
    decide
  -- either alternative of the hypothesis gives the Ramsey alternative for `C`
  have conv : ∀ (N : ℕ) (C : SimpleGraph (Fin N)),
      ((∃ v : Fin 5 → Fin N, Function.Injective v ∧
          C.Adj (v 0) (v 1) ∧ C.Adj (v 1) (v 2) ∧ C.Adj (v 2) (v 3) ∧ C.Adj (v 3) (v 4) ∧
          C.Adj (v 4) (v 0) ∧ C.Adj (v 0) (v 2) ∧ C.Adj (v 1) (v 3)) ∨
        (∃ g : Fin n → Fin N, Function.Injective g ∧ ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v))) →
      ((SimpleGraph.cycleGraph 5 ⊔ SimpleGraph.edge 0 2 ⊔ SimpleGraph.edge 1 3).IsContained C ∨
        H.IsContained Cᶜ) := by
    intro N C hC
    rcases hC with ⟨v, hv, h01, h12, h23, h34, h40, h02, h13⟩ | ⟨g, hg, hgC⟩
    · left
      refine ⟨⟨⟨v, ?_⟩, hv⟩⟩
      intro a b hab
      rcases hG a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals first
        | assumption
        | (rw [SimpleGraph.adj_comm]; assumption)
    · right
      refine ⟨⟨⟨g, ?_⟩, hg⟩⟩
      intro a b hab
      rw [SimpleGraph.compl_adj]
      exact ⟨hg.ne hab.ne, hgC a b hab⟩
  have bound : ∀ N : ℕ, (∀ C : SimpleGraph (Fin N),
      (∃ v : Fin 5 → Fin N, Function.Injective v ∧
          C.Adj (v 0) (v 1) ∧ C.Adj (v 1) (v 2) ∧ C.Adj (v 2) (v 3) ∧ C.Adj (v 3) (v 4) ∧
          C.Adj (v 4) (v 0) ∧ C.Adj (v 0) (v 2) ∧ C.Adj (v 1) (v 3)) ∨
        (∃ g : Fin n → Fin N, Function.Injective g ∧ ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v))) →
      SimpleGraph.graphRamsey
        (SimpleGraph.cycleGraph 5 ⊔ SimpleGraph.edge 0 2 ⊔ SimpleGraph.edge 1 3) H ≤ N := by
    intro N hN
    unfold SimpleGraph.graphRamsey
    apply Nat.sInf_le
    rw [Set.mem_setOf_eq]
    intro C
    exact conv N C (hN C)
  -- ordered adjacent pairs `p.1 < p.2` inject into the edge set
  have cardle : ∀ T : Finset (Fin n × Fin n), (∀ p ∈ T, p.1 < p.2 ∧ H.Adj p.1 p.2) →
      T.card ≤ H.edgeSet.ncard := by
    intro T hT
    have hf : ∀ p ∈ (↑T : Set (Fin n × Fin n)),
        (fun p : Fin n × Fin n => s(p.1, p.2)) p ∈ H.edgeSet := by
      intro p hp
      exact (SimpleGraph.mem_edgeSet H).mpr (hT p (Finset.mem_coe.mp hp)).2
    have hinj : Set.InjOn (fun p : Fin n × Fin n => s(p.1, p.2)) (↑T : Set (Fin n × Fin n)) := by
      intro p hp q hq hpq
      have e : s(p.1, p.2) = s(q.1, q.2) := hpq
      have h1 := (hT p (Finset.mem_coe.mp hp)).1
      have h2 := (hT q (Finset.mem_coe.mp hq)).1
      rcases Sym2.eq_iff.mp e with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Prod.ext e1 e2
      · rw [e1, e2] at h1
        exact absurd h1 (lt_asymm h2)
    rw [← Set.ncard_coe_finset T]
    exact Set.ncard_le_ncard_of_injOn _ hf hinj
  have hfin : ∀ T : Finset (Fin n × Fin n), (∀ p ∈ T, p.1 < p.2 ∧ H.Adj p.1 p.2) →
      SimpleGraph.graphRamsey
        (SimpleGraph.cycleGraph 5 ⊔ SimpleGraph.edge 0 2 ⊔ SimpleGraph.edge 1 3) H ≤ C₀ * T.card →
      (SimpleGraph.graphRamsey
        (SimpleGraph.cycleGraph 5 ⊔ SimpleGraph.edge 0 2 ⊔ SimpleGraph.edge 1 3) H : ℝ) ≤
        (C₀ : ℝ) * (H.edgeSet.ncard : ℝ) := by
    intro T hT hRT
    have h2 : SimpleGraph.graphRamsey
        (SimpleGraph.cycleGraph 5 ⊔ SimpleGraph.edge 0 2 ⊔ SimpleGraph.edge 1 3) H ≤
        C₀ * H.edgeSet.ncard :=
      le_trans hRT (Nat.mul_le_mul (le_refl C₀) (cardle T hT))
    exact_mod_cast h2
  have hiso : ∀ v : Fin n, ∃ w : Fin n, H.Adj v w := fun v =>
    SimpleGraph.degree_pos_iff_exists_adj.mp (hdeg v)
  have hR := bound _ (h n H hiso)
  refine hfin _ ?_ hR
  intro p hp
  exact (Finset.mem_filter.mp hp).2
