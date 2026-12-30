import BerryC.Choices

/-!
The beta specialization of the suggested amendment to Conjecture C
in D. A. Berry (1972), pp. 893 and 897. The right arm's advantage
is the negative of the left-minus-right difference used in Choices.
Here a,b are the left shapes. The right shapes r,s receive increments i,j.
-/

namespace Amendment

open Choices

noncomputable def delta (a b r s : ℝ) (n : ℕ) : ℝ :=
  let v := choices a b r s n
  v.2 - v.1

def RevisedC (n : ℕ) : Prop :=
  ∀ a b r s i j : ℝ, 0 < a → 0 < b → 0 < r → 0 < s → 0 ≤ i → 0 ≤ j →
    (r+i) / (r+i+(s+j)) ≤ r / (r+s) →
    delta a b (r+i) (s+j) n ≤ 0 →
    delta a b (r+i) (s+j) n ≤ delta a b r s n

theorem delta_gap (a b q t : ℝ) (n : ℕ) :
    delta a b (q*t) ((1-q)*t) n = -gap a b q t n := by
  simp only [delta, gap, neg_sub]

end Amendment
