import BerryC.KnownArm
import BerryC.Dominance

/-!
A quantitative estimate for large concentrations. With n pulls left,
if no right posterior mean can exceed y + e then the excess over the
constant-alternative game is at most n * e. We give an elementary
sufficient condition for this, without taking any limits in policies.
-/

noncomputable section
namespace Berry

def Cap (R : Arm) (y e : ℝ) (n : ℕ) := R.x + n / R.mass ≤ y+e

namespace Cap

variable {R : Arm} {y e : ℝ} {n : ℕ}

lemma S (h : Cap R y e (n+1)) : Cap R.S y e n := by
  apply le_trans _ h
  rw [R.sx, R.sm, Arm.x, ← add_div, ← add_div, Nat.cast_succ]
  rw [show R.a + 1 + ↑n = R.a + (↑n + 1) by ring]
  exact div_le_div_of_nonneg_left (add_nonneg R.pa.le (by positivity)) R.pm (by linarith)

lemma F (h : Cap R y e (n+1)) : Cap R.F y e n := by
  apply le_trans _ h.S
  rw [R.fm, R.sm]
  exact add_le_add_left (R.xf.trans R.xs).le _

lemma keep (h : Cap R y e (n+1)) : Cap R y e n := by
  apply le_trans _ h
  rw [Nat.cast_succ]
  exact add_le_add_right (div_le_div_of_nonneg_right (by linarith) R.pm.le) _

lemma now (h : Cap R y e n) : R.x ≤ y+e :=
  le_trans (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) R.pm.le)) h

end Cap

variable (L R : Arm) (y e : ℝ) (n : ℕ)

lemma V_approx (he : 0 ≤ e) (h : Cap R y e n) : V L R n ≤ K L y n + n * e := by
  induction n generalizing L R with
  | zero => simp [V_zero, K]
  | succ n ih =>
    apply max_le
    · rw [A_step, Nat.cast_succ]
      have hA := L.E_le (ih L.S R h.keep) (ih L.F R h.keep)
      have hk := KA_le L y n
      rw [KA] at hk
      rw [L.E_shift] at hA
      linarith
    · rw [B_step, Nat.cast_succ]
      have hB := R.E_le (ih L R.S h.S) (ih L R.F h.F)
      rw [R.E_const] at hB
      linarith [K_add L y n, h.now]

lemma A_approx (he : 0 ≤ e) (h : Cap R y e n) :
    A L R (n+1) ≤ KA L y n + n*e := by
  rw [A_step, KA]
  have hA := L.E_le (V_approx L.S R y e n he h) (V_approx L.F R y e n he h)
  rw [L.E_shift] at hA
  linarith

lemma scale_cap (he : 0 < e) :
    ∃ (t : ℝ) (ht : 1 ≤ t), Cap (R.scale t ht) R.x e n := by
  have hp := R.pm
  let t := 1 + (n : ℝ)/(e*R.mass)
  have ht : 1 ≤ t := le_add_of_nonneg_right (by positivity)
  refine ⟨t, ht, ?_⟩
  rw [Cap, Arm.scale_x]
  apply add_le_add_right
  apply (div_le_iff₀ (R.scale t ht).pm).2
  rw [R.scale_mass]
  dsimp only [t]
  field_simp
  nlinarith [mul_pos he hp]

/-- A strict gain over the constant alternative entails a strict drop
for a suitable finite increase in the right arm's concentration. -/
lemma scale_drop (h : KA L R.x n < A L R (n+1)) :
    ∃ (t : ℝ) (ht : 1 ≤ t), A L (R.scale t ht) (n+1) < A L R (n+1) := by
  let e := (A L R (n+1) - KA L R.x n) / (↑n+1)
  have hp : (0 : ℝ) < ↑n+1 := by positivity
  have he : 0 < e := div_pos (sub_pos.mpr h) hp
  obtain ⟨t, ht, hcap⟩ := scale_cap R e n he
  refine ⟨t, ht, (A_approx L _ _ _ n he.le hcap).trans_lt ?_⟩
  have hh : e*(↑n+1) = A L R (n+1) - KA L R.x n := div_mul_cancel₀ _ hp.ne'
  linarith

end Berry
