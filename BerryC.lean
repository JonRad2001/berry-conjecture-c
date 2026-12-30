import BerryC.FourOrMore
import BerryC.UpToThree
import BerryC.IntegerData
import BerryC.Examples
import BerryC.LemmaS

/-!
# Berry's suggested repair of Conjecture C

Two slot machines pay 0 or 1 with unknown, independent success rates.
The rates have beta priors with positive real shapes, and n pulls remain.

* `Choices.choices a b c d n` is the pair of optimal expected totals if the
  first pull is forced to be left or right.
* `Amendment.delta a b c d n` is the advantage of pulling right first.
* `Amendment.RevisedC n` is Conjecture C of Berry (1972), p. 893, with the
  extra condition proposed on p. 897, for beta priors and n pulls.
* `Choices.gap a b q s n` is the advantage of pulling left first if the
  right machine has mean q and concentration s.
-/

/-- The proposed condition repairs the conjecture for beta priors exactly
when at most three pulls remain. -/
theorem amendment_iff (n : ℕ) : Amendment.RevisedC n ↔ n ≤ 3 := by
  constructor
  · intro h
    by_contra hn
    exact bad_all n (by omega) h
  · exact good_small n

/-- The positive part of the left advantage never falls when the right
machine keeps its mean and gains concentration. -/
def PositivePartGrows (n : ℕ) : Prop :=
  ∀ a b q : ℝ, 0 < a → 0 < b → 0 < q → q < 1 → ∀ s t : ℝ, 0 < s → s ≤ t →
    max (Choices.gap a b q s n) 0 ≤ max (Choices.gap a b q t n) 0

/-- Hypothesis H1 of Popawala's notes holds exactly up to three pulls. -/
theorem positive_part_iff (n : ℕ) : PositivePartGrows n ↔ n ≤ 3 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨a, b, c, d, i, j, ha, hb, hc, hd, hi, hj, hm, hlt, hs⟩ :=
      Berry.witnesses n (by omega)
    have p : 0 < c + d := by linarith
    have p' : 0 < c + i + (d + j) := by linarith
    have e1 : c/(c+d)*(c+d) = c := div_mul_cancel₀ _ p.ne'
    have e2 : c/(c+d)*(c+i+(d+j)) = c+i := by rw [← hm]; exact div_mul_cancel₀ _ p'.ne'
    have g1 := Amendment.delta_gap a b (c/(c+d)) (c+d) n
    have g2 := Amendment.delta_gap a b (c/(c+d)) (c+i+(d+j)) n
    rw [e1, show (1-c/(c+d))*(c+d) = d by linarith] at g1
    rw [e2, show (1-c/(c+d))*(c+i+(d+j)) = d+j by linarith] at g2
    have k := h a b (c/(c+d)) ha hb (div_pos hc p) ((div_lt_one p).2 (by linarith))
      (c+d) (c+i+(d+j)) p (by linarith)
    rw [max_eq_left (by linarith), max_eq_left (by linarith)] at k
    linarith
  · intro hn a b q ha hb hq hq' s t hs hst
    have ht : 1 ≤ t/s := (one_le_div hs).2 hst
    let L : Berry.Arm := ⟨a, b, ha, hb⟩
    let R : Berry.Arm := ⟨q*s, (1-q)*s, mul_pos hq hs, mul_pos (by linarith) hs⟩
    have e : Choices.gap a b q t n = Berry.D L (R.scale (t/s) ht) n := by
      have x : t/s*(q*s) = q*t := by field_simp
      have y : t/s*((1-q)*s) = (1-q)*t := by field_simp
      change _ = (Choices.choices a b (t/s*(q*s)) (t/s*((1-q)*s)) n).1 -
        (Choices.choices a b (t/s*(q*s)) (t/s*((1-q)*s)) n).2
      rw [x, y]; rfl
    rw [e]
    change max (Berry.D L R n) 0 ≤ _
    rcases le_or_gt (Berry.D L R n) 0 with h | h
    · rw [max_eq_right h]; exact le_max_right _ _
    · rw [max_eq_left h.le]
      exact (Berry.small L R ht hn h).trans (le_max_left _ _)

/-- Whole numbers of further observations suffice at every horizon from four
on. The first record keeps the mean of the right machine, the second record
has one more failure and lowers it. Both make the right machine look better. -/
theorem integer_records (n : ℕ) (hn : 4 ≤ n) :
    ∃ a b c d : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ ∃ i j : ℕ, 0 < i ∧ 0 < j ∧
      (c+i)/(c+i+(d+j)) = c/(c+d) ∧ (c+i)/(c+i+(d+j+1)) < c/(c+d) ∧
      Amendment.delta a b c d n < Amendment.delta a b (c+i) (d+j) n ∧
      Amendment.delta a b (c+i) (d+j) n < 0 ∧
      Amendment.delta a b c d n < Amendment.delta a b (c+i) (d+j+1) n ∧
      Amendment.delta a b (c+i) (d+j+1) n < 0 := by
  obtain ⟨L, R, i, j, h⟩ := Berry.records_all n hn
  exact ⟨L.a, L.b, R.a, R.b, L.pa, L.pb, R.pa, R.pb, i, j, h⟩
