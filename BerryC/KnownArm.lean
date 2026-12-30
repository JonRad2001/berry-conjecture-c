import BerryC.Arms

/-!
Comparison to one unknown arm with a known, constant alternative.
The comparison follows directly from the Bellman recursion, including
the possibility of returning to L after playing the known arm.
-/

noncomputable section
namespace Berry

def K (L : Arm) (y : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => max (L.x + L.E (K L.S y n) (K L.F y n)) ((↑n+1)*y)

/-- Known-alternative value of a forced L pull with n further pulls. -/
def KA (L : Arm) (y : ℝ) (n : ℕ) := L.x + L.E (K L.S y n) (K L.F y n)

variable (L R : Arm) (y : ℝ) (n : ℕ)

lemma K_step : K L y (n+1) = max (KA L y n) ((↑n+1)*y) := by rw [K]; rfl

lemma KA_le : KA L y n ≤ K L y (n+1) := by rw [K_step]; exact le_max_left _ _

lemma K_y : n*y ≤ K L y n := by
  cases n with
  | zero => simp [K]
  | succ n => rw [K_step, Nat.cast_succ]; exact le_max_right _ _

lemma K_x : n*L.x ≤ K L y n := by
  induction n generalizing L with
  | zero => simp [K]
  | succ n ih =>
    apply le_trans _ (KA_le L y n)
    have h := L.E_le (ih L.S) (ih L.F)
    rw [L.E_mul, L.E_x] at h
    rw [KA, Nat.cast_succ]; linarith

lemma K_add : K L y n + y ≤ K L y (n+1) := by
  induction n generalizing L with
  | zero => simp [K]
  | succ n ih =>
    rw [K_step L y n, ← max_add_add_right]
    apply max_le
    · apply le_trans _ (KA_le L y (n+1))
      have h := L.E_le (ih L.S) (ih L.F)
      rw [L.E_shift] at h
      unfold KA
      linarith
    · have h := K_y L y (n+1+1)
      simp only [Nat.cast_succ] at h
      linarith

lemma K_choose (h : y < L.x) : K L y (n+1) = KA L y n := by
  have hp : (0 : ℝ) < ↑n+1 := by positivity
  have hx := K_x L y (n+1)
  rw [Nat.cast_succ, K_step] at hx
  have hlt : (↑n+1)*y < max (KA L y n) ((↑n+1)*y) :=
    (mul_lt_mul_of_pos_left h hp).trans_le hx
  rw [K_step, max_eq_left (le_of_lt (lt_max_iff.mp hlt |>.resolve_right (lt_irrefl _)))]

lemma K_below : K L R.x n ≤ V L R n := by
  induction n generalizing L with
  | zero => rw [K, V_zero]
  | succ n ih =>
    rw [K_step]
    apply max_le
    · apply le_trans _ (A_le L R (n+1))
      rw [KA, A_step]
      exact add_le_add_right (L.E_le (ih L.S) (ih L.F)) _
    · simpa only [Nat.cast_succ] using V_lower L R (n+1)

lemma KA_below : KA L R.x n ≤ A L R (n+1) := by
  rw [KA, A_step]
  exact add_le_add_right (L.E_le (K_below L.S R n) (K_below L.F R n)) _

lemma KA_lower :
    L.x + L.E (n*L.S.x) (n*y) ≤ KA L y n :=
  add_le_add_right (L.E_le (K_x L.S y n) (K_y L.F y n)) _

lemma K_one : K L y 1 = max L.x y := by
  rw [K_step, KA, K, K, L.E_const]
  simp

end Berry
