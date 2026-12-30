import BerryC.Certificates

/-!
Test of Lemma S in Step 1 of Rishi Popawala's research notes, revision
787933ceaec99e654b41e8f249cf93c6b4f5fb3b. Here n includes the prescribed play.
This monotonicity statement is stronger than Berry's Conjecture B.
-/

namespace LemmaS13

open Evidence Choices Amendment

def LemmaS : Prop :=
  ∀ a b q : ℝ, 0 < a → 0 < b → 0 < q → q < 1 → q ≤ a/(a+b) →
    ∀ n : ℕ, 1 ≤ n → ∀ s t : ℝ, 0 < s → s ≤ t →
      max (gap a b q s n) 0 ≤ max (gap a b q t n) 0

/-- The left arm has a higher mean and is less concentrated at both endpoints. -/
theorem strict_mean :
    let a : ℝ := 6/29
    let b : ℝ := 11/29
    let q : ℝ := 10/29
    q < a/(a+b) ∧ a+b < 38 ∧ 0 < gap a b q 39 13 ∧
    gap a b q 38 13 - gap a b q 39 13 = 5940556699/8625273919898220 := by
  have x := strictBefore
  have y := strictAfter
  dsimp only
  rw [← neg_neg (gap _ _ _ 39 _), ← neg_neg (gap _ _ _ 38 _),
    ← delta_gap, ← delta_gap]
  norm_num at x y ⊢
  rw [x, y]
  norm_num

/-- Even equality of the means is enough to see the decrease. -/
theorem equal_mean :
    let a : ℝ := 45/208
    let b : ℝ := 85/208
    let q : ℝ := 9/26
    q = a/(a+b) ∧ a+b < 42 ∧ 0 < gap a b q 43 13 ∧
    gap a b q 42 13 - gap a b q 43 13 =
    1532849041497237138405/2590749635903405925747728384 := by
  have x := equalBefore
  have y := equalAfter
  dsimp only
  rw [← neg_neg (gap _ _ _ 43 _), ← neg_neg (gap _ _ _ 42 _),
    ← delta_gap, ← delta_gap]
  norm_num at x y ⊢
  rw [x, y]
  norm_num

theorem not_lemmaS : ¬ LemmaS := by
  intro h
  have w := strict_mean
  dsimp only at w
  have claim := h (6/29) (11/29) (10/29) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) w.1.le 13 (by decide) 38 39 (by norm_num) (by norm_num)
  rw [max_eq_left w.2.2.1.le] at claim
  have c := le_trans (le_max_left _ _) claim
  have e := sub_nonpos.mpr c
  rw [w.2.2.2] at e
  norm_num at e

end LemmaS13
