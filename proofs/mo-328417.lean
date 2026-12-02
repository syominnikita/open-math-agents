import OMAStatements.S_mo_328417

/-!
Credit: @syominnikita

For Lemma 3.7 we check the example proposed by ericc. Every window has two
even indices, but no subset of the evens contains adjacent indices.

For Lemma 3.8 the factor multiplying the available bound on `k = |J'₁|`
is negative, which reverses its direction. Moreover, take the two starting
points zero and one and the same singleton target {1} in both windows.
-/

open OMA.S_mo_328417

theorem OMA.solution : type_of% @OMA.S_mo_328417.main := by
  refine ⟨by decide, by decide, ?_, ?_, by decide, ?_, ?_⟩
  · intro i hi
    have hw : ∀ j ∈ ericcI, (Finset.Icc j (j + 3) ∩ ericcJ).card = 2 := by decide
    rw [hw i hi]
    norm_num
  · intro K hK
    have hgap : ∀ j ∈ ericcJ, j + 1 ∉ ericcJ := by decide
    have hzero : shiftedOverlap K 1 = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro x hx hx'
      exact hgap x (hK hx) (hK hx')
    have hcard : ericcI.card = 9 := by decide
    rw [hzero, Finset.card_empty, hcard]
    norm_num
  · intro δ a b k hδ hδ' hk
    have hscale : 0 < δ / (1 - δ) := div_pos hδ (sub_pos.mpr hδ')
    have hstrict := mul_lt_mul_of_pos_left hk hscale
    have hcancel : δ / (1 - δ) * ((1 - δ) * a) = δ * a := by
      field_simp [ne_of_gt (sub_pos.mpr hδ')]
    rw [hcancel] at hstrict
    linarith
  · intro h
    have hwin₀ : DenseWindows {0} {1} 1 (1 / 10) := by
      intro i hi
      have hi' : i = 0 := Finset.mem_singleton.mp hi
      subst i
      have hc : (Finset.Icc 0 (0 + 1) ∩ ({1} : Finset ℕ)).card = 1 := by decide
      rw [hc]
      norm_num
    have hwin₁ : DenseWindows {1} {1} 1 (1 / 10) := by
      intro i hi
      have hi' : i = 1 := Finset.mem_singleton.mp hi
      subst i
      have hc : (Finset.Icc 1 (1 + 1) ∩ ({1} : Finset ℕ)).card = 1 := by decide
      rw [hc]
      norm_num
    obtain ⟨K₁, K₂, h₁, h₂, _, hbound⟩ :=
      h 2 1 (1 / 10) {0} {1} {1} {1} (by decide) (by norm_num)
        (by decide) (by decide) (by decide) (by decide) hwin₀ hwin₁ (by decide)
    have hle : (K₁ ∪ K₂).card ≤ 1 := by
      simpa using Finset.card_le_card (Finset.union_subset h₁ h₂)
    have hcard : (({0} : Finset ℕ) ∪ {1}).card = 2 := by decide
    rw [hcard] at hbound
    have hle' : ((K₁ ∪ K₂).card : ℝ) ≤ 1 := by exact_mod_cast hle
    linarith
