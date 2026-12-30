import BerryC.Certificates

/-!
Counterexamples to the proposed amendment on p. 897 of Berry (1972).
At four pulls we use strictly positive real shapes as in the paper.
At sixteen pulls we can even insist on identical initial priors and
integer counts of observations, with a strictly decreasing posterior mean.
-/

namespace Amendment

open Evidence

/-- The extra hypothesis of Berry's note holds strictly after the update.
The old and new right-arm means are equal, and the advantage increases. -/
theorem four_example :
    let a : ℝ := 1/10
    let b : ℝ := 4/15
    let r : ℝ := 289/66
    let s : ℝ := 272/66
    let i : ℝ := 17/66
    let j : ℝ := 16/66
    (r+i) / (r+i+(s+j)) = r / (r+s) ∧
    delta a b (r+i) (s+j) 4 < 0 ∧
    delta a b r s 4 < delta a b (r+i) (s+j) 4 := by
  have x := fourBefore
  have y := fourAfter
  norm_num at x y ⊢
  rw [x, y]
  norm_num

theorem bad_four : ¬ RevisedC 4 := by
  intro h
  have witness := four_example
  dsimp only at witness
  exact witness.2.2.not_ge
    (h (1/10) (4/15) (289/66) (272/66) (17/66) (16/66)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) witness.1.le witness.2.1.le)

/-- Both arms start with the same beta prior. Only the right arm receives data.
Its record changes from 8 successes in 32 trials to 9 in 36 trials. -/
noncomputable def record (a b : ℝ) (m : ℕ) :=
  delta a b (a+m) (b+3*m) 16

noncomputable def mean (a b : ℝ) (m : ℕ) :=
  (a+m) / (a+m+(b+3*m))

theorem common_equal :
    let a : ℝ := 5/64
    let b : ℝ := 15/64
    mean a b 0 = 1/4 ∧ mean a b 8 = 1/4 ∧ mean a b 9 = 1/4 ∧
    record a b 8 < record a b 9 ∧ record a b 9 < 0 := by
  have x := updateBefore
  have y := updateAfter
  dsimp only [mean, record]
  norm_num at x y ⊢
  rw [x, y]
  norm_num

theorem common_strict :
    let a : ℝ := 13/169
    let b : ℝ := 38/169
    mean a b 9 < mean a b 8 ∧ mean a b 8 < mean a b 0 ∧
    record a b 8 < record a b 9 ∧ record a b 9 < 0 := by
  have x := lowerBefore
  have y := lowerAfter
  dsimp only [mean, record]
  norm_num at x y ⊢
  rw [x, y]
  norm_num

theorem bad_sixteen : ¬ RevisedC 16 := by
  intro h
  have witness := common_strict
  have bad := h (13/169) (38/169) (13/169+8) (38/169+24) 1 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  dsimp only [record, mean] at witness
  have x := witness.2.2.1
  have y := witness.2.2.2
  norm_num at x y bad
  exact x.not_ge (bad y.le)

end Amendment
