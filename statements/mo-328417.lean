import Mathlib

/-!
# The covering estimates in §3.3 of Hochman's paper

Source: https://mathoverflow.net/questions/328417, asked by ericc.
Paper: https://doi.org/10.4007/annals.2014.180.2.7, Lemmas 3.7 and 3.8.
Credit: @syominnikita

Intervals are closed integer intervals, as printed in the paper. The question asks
whether ericc's data falsify the inclusion and bound in Lemma 3.7, and why the marked
inequality in the proof of Lemma 3.8 holds. The latter inequality can go strictly
the other way. Its lemma also fails under the printed hypotheses.
-/

namespace OMA.S_mo_328417

/-- Local density in the closed interval starting at each member of `I`. -/
def DenseWindows (I J : Finset ℕ) (m : ℕ) (δ : ℝ) : Prop :=
  ∀ i ∈ I, (1 - δ) * m ≤ ((Finset.Icc i (i + m) ∩ J).card : ℝ)

/-- The set `J ∩ (J - l)`, expressed without truncated subtraction. -/
def shiftedOverlap (J : Finset ℕ) (l : ℕ) : Finset ℕ :=
  J.filter fun x => x + l ∈ J

/-- ericc's example for Lemma 3.7. -/
def ericcI : Finset ℕ := Finset.Icc 0 8
def ericcJ : Finset ℕ := {0, 2, 4, 6, 8, 10, 12}
def ericcStarts : Finset ℕ := {0, 4, 8}

/-- The right-hand side of the printed inclusion, at the chosen shift one. -/
def claimedIncluded : Finset ℕ :=
  ericcStarts.biUnion fun i => ericcJ ∩ Finset.Icc i (i + 2)

/-- The candidate `J'` constructed in the proof, with windows of length parameter three. -/
def ericcChosen : Finset ℕ :=
  ericcJ ∩ ericcStarts.biUnion fun i => Finset.Icc i (i + 3)

/-- The assertion of Lemma 3.8 under the same window hypothesis as Lemma 3.7. -/
def covering38 : Prop :=
  ∀ (n m : ℕ) (δ : ℝ) (I₁ J₁ I₂ J₂ : Finset ℕ),
    0 < m → 0 < δ →
    I₁ ⊆ Finset.Icc 0 n → J₁ ⊆ Finset.Icc 0 n →
    I₂ ⊆ Finset.Icc 0 n → J₂ ⊆ Finset.Icc 0 n →
    DenseWindows I₁ J₁ m δ → DenseWindows I₂ J₂ m δ → Disjoint I₁ I₂ →
    ∃ (K₁ K₂ : Finset ℕ), K₁ ⊆ J₁ ∧ K₂ ⊆ J₂ ∧ Disjoint K₁ K₂ ∧
      (1 - δ) ^ 2 * (I₁ ∪ I₂).card ≤ ((K₁ ∪ K₂).card : ℝ)

theorem main :
    ericcI ⊆ Finset.Icc 0 12 ∧ ericcJ ⊆ Finset.Icc 0 12 ∧
    DenseWindows ericcI ericcJ 3 (1 / 2) ∧
    (∀ K ⊆ ericcJ, ((shiftedOverlap K 1).card : ℝ) <
      (1 - (1 : ℝ) / 2 - 1 / 3) * ericcI.card) ∧
    ¬ claimedIncluded ⊆ shiftedOverlap ericcChosen 1 ∧
    (∀ δ a b k : ℝ, 0 < δ → δ < 1 → (1 - δ) * a < k →
      a + b - δ / (1 - δ) * k < (1 - δ) * a + b) ∧
    ¬ covering38 := by
  sorry

end OMA.S_mo_328417
