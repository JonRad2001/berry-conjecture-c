import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
Two changes of the optimal first arm in four pulls.
All four beta shapes are positive in the example.  The horizon includes
the forced initial pull.  The two arms have independent Bernoulli rewards.
-/

namespace Choices

/-- Bellman values with the first choice forced. The first field forces
the left arm, the second the right arm. At zero pulls both values are zero. -/
def choices {K : Type} [Field K] [LinearOrder K]
    (a b c d : K) : ℕ → K × K
  | 0 => (0, 0)
  | n+1 =>
      let best := fun p : K × K => max p.1 p.2
      ((a * (1 + best (choices (a+1) b c d n)) +
        b * best (choices a (b+1) c d n)) / (a+b),
       (c * (1 + best (choices a b (c+1) d n)) +
        d * best (choices a b c (d+1) n)) / (c+d))

def gap {K : Type} [Field K] [LinearOrder K] (a b q s : K) (n : ℕ) : K :=
  let v := choices a b (q*s) ((1-q)*s) n
  v.1 - v.2

/-- Cast commutes with the recursion, including optimization. -/
theorem cast_choices (a b c d : ℚ) (n : ℕ) :
    ((choices a b c d n).1 : ℝ) = (choices (a : ℝ) b c d n).1 ∧
    ((choices a b c d n).2 : ℝ) = (choices (a : ℝ) b c d n).2 := by
  induction n generalizing a b c d with
  | zero => simp [choices]
  | succ n ih =>
    simp only [choices, Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_mul, Rat.cast_max,
      (ih _ _ _ _).1, (ih _ _ _ _).2, and_self]

theorem cast_gap (a b q s : ℚ) (n : ℕ) :
    (gap (K := ℚ) a b q s n : ℝ) = gap (a : ℝ) b q s n := by
  simp only [gap, Rat.cast_sub, (cast_choices _ _ _ _ _).1, (cast_choices _ _ _ _ _).2,
    Rat.cast_mul, Rat.cast_one]

/-- First arm Beta(1/10,4/15), second arm of mean 17/33 and mass s. -/
noncomputable def D (s : ℝ) : ℝ := gap (1/10) (4/15) (17/33) s 4

theorem at_eight : D 8 = -(568192/313837821) := by
  have h : gap (1/10 : ℚ) (4/15) (17/33) 8 4 = -(568192/313837821) := by
    decide +kernel
  have e := congrArg (fun x : ℚ => (x : ℝ)) h
  simpa only [D, cast_gap, Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using e

theorem at_nine : D 9 = 848/58118115 := by
  have h : gap (1/10 : ℚ) (4/15) (17/33) 9 4 = 848/58118115 := by
    decide +kernel
  have e := congrArg (fun x : ℚ => (x : ℝ)) h
  simpa only [D, cast_gap, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using e

theorem at_ten : D 10 = -(944/106725993) := by
  have h : gap (1/10 : ℚ) (4/15) (17/33) 10 4 = -(944/106725993) := by
    decide +kernel
  have e := congrArg (fun x : ℚ => (x : ℝ)) h
  simpa only [D, cast_gap, Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using e

theorem two_switches : D 8 < 0 ∧ 0 < D 9 ∧ D 10 < 0 := by
  rw [at_eight, at_nine, at_ten]
  norm_num

/-- Unrestricted H1 in Step 3 of Popawala's notes. -/
def H1 : Prop :=
  ∀ a b q : ℝ, 0 < a → 0 < b → 0 < q → q < 1 → ∀ n : ℕ, 1 ≤ n →
    ∀ s t : ℝ, 0 < s → s ≤ t →
      max (gap a b q s n) 0 ≤ max (gap a b q t n) 0

theorem not_H1 : ¬ H1 := by
  intro h
  have bad : max (D 9) 0 ≤ max (D 10) 0 :=
    h (1/10) (4/15) (17/33) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) 4 (by norm_num) 9 10 (by norm_num) (by norm_num)
  rw [max_eq_left two_switches.2.1.le, max_eq_right two_switches.2.2.le] at bad
  exact (not_le_of_gt two_switches.2.1) bad

end Choices
