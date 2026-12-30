import BerryC.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Elementary Bellman bounds for two independent beta priors.
The finite values below are projections of Choices.choices.
-/

noncomputable section
namespace Berry

structure Arm where
  a : ℝ
  b : ℝ
  pa : 0 < a
  pb : 0 < b

namespace Arm

variable (L : Arm)

def mass : ℝ := L.a + L.b
def x : ℝ := L.a / L.mass
def S : Arm := ⟨L.a+1, L.b, by linarith [L.pa], L.pb⟩
def F : Arm := ⟨L.a, L.b+1, L.pa, by linarith [L.pb]⟩
def E (u v : ℝ) : ℝ := L.x*u + (1-L.x)*v

lemma pm : 0 < L.mass := add_pos L.pa L.pb
lemma px : 0 < L.x := div_pos L.pa L.pm
lemma xu : L.x < 1 := (div_lt_one L.pm).2 (lt_add_of_pos_right _ L.pb)
lemma xb : 0 < 1-L.x := sub_pos.2 L.xu

lemma sm : L.S.mass = L.mass+1 := by simp only [mass, S]; ring
lemma fm : L.F.mass = L.mass+1 := by simp only [mass, F]; ring
lemma sx : L.S.x = (L.a+1)/(L.mass+1) := by rw [x, sm]; rfl
lemma fx : L.F.x = L.a/(L.mass+1) := by rw [x, fm]; rfl

lemma xs : L.x < L.S.x := by
  rw [sx, x]
  apply (div_lt_div_iff₀ L.pm (add_pos L.pm zero_lt_one)).2
  unfold mass
  linarith [L.pb]

lemma xf : L.F.x < L.x := by
  rw [fx, x]
  apply div_lt_div_of_pos_left L.pa L.pm
  linarith

lemma E_le {u v u' v' : ℝ} (hu : u ≤ u') (hv : v ≤ v') : L.E u v ≤ L.E u' v' :=
  add_le_add (mul_le_mul_of_nonneg_left hu L.px.le) (mul_le_mul_of_nonneg_left hv L.xb.le)

lemma E_lt_s {u v u' v' : ℝ} (hu : u < u') (hv : v ≤ v') : L.E u v < L.E u' v' :=
  add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu L.px) (mul_le_mul_of_nonneg_left hv L.xb.le)

lemma E_lt_f {u v u' v' : ℝ} (hu : u ≤ u') (hv : v < v') : L.E u v < L.E u' v' :=
  add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hu L.px.le) (mul_lt_mul_of_pos_left hv L.xb)

lemma E_const (u : ℝ) : L.E u u = u := by unfold E; ring
lemma E_shift (u v t : ℝ) : L.E (u+t) (v+t) = L.E u v + t := by unfold E; ring
lemma E_mul (u v t : ℝ) : L.E (t*u) (t*v) = t*L.E u v := by unfold E; ring
lemma E_x : L.E L.S.x L.F.x = L.x := by
  rw [E, sx, fx, x]
  have := L.pm
  field_simp
  ring

end Arm

def both (x y : ℝ) : ℝ := x + y - x*y

lemma both_swap (x y : ℝ) : both x y = both y x := by unfold both; ring
lemma Arm.x_le_both (L R : Arm) : L.x ≤ both L.x R.x := by
  unfold both
  linarith [mul_pos L.xb R.px]

lemma Arm.E_both (L : Arm) (y : ℝ) :
    L.E (both L.S.x y) (both L.F.x y) = both L.x y := by
  calc
    _ = both (L.E L.S.x L.F.x) y := by unfold both Arm.E; ring
    _ = _ := by rw [L.E_x]

variable (L R : Arm) (n : ℕ)

def A (L R : Arm) (n : ℕ) := (Choices.choices L.a L.b R.a R.b n).1
def B (L R : Arm) (n : ℕ) := (Choices.choices L.a L.b R.a R.b n).2
def V (L R : Arm) (n : ℕ) := max (A L R n) (B L R n)

lemma A_step : A L R (n+1) = L.x + L.E (V L.S R n) (V L.F R n) := by
  change (L.a * (1 + V L.S R n) + L.b * V L.F R n) / (L.a + L.b) = _
  unfold Arm.E Arm.x Arm.mass
  have := L.pa
  have := L.pb
  field_simp
  ring

lemma B_step : B L R (n+1) = R.x + R.E (V L R.S n) (V L R.F n) := by
  change (R.a * (1 + V L R.S n) + R.b * V L R.F n) / (R.a + R.b) = _
  unfold Arm.E Arm.x Arm.mass
  have := R.pa
  have := R.pb
  field_simp
  ring

lemma V_zero : V L R 0 = 0 := max_self _
lemma A_le : A L R n ≤ V L R n := le_max_left _ _
lemma B_le : B L R n ≤ V L R n := le_max_right _ _

lemma B_lower : n * R.x ≤ B L R n := by
  induction n generalizing R with
  | zero => rw [Nat.cast_zero, zero_mul]; exact le_rfl
  | succ n ih =>
    rw [B_step]
    have h := R.E_le ((ih R.S).trans (B_le L R.S n)) ((ih R.F).trans (B_le L R.F n))
    rw [R.E_mul, R.E_x] at h
    rw [Nat.cast_succ]; linarith

lemma V_lower : n * R.x ≤ V L R n := (B_lower L R n).trans (B_le L R n)

lemma A_bound (h : ∀ L R, V L R n ≤ n * both L.x R.x) :
    A L R (n+1) ≤ L.x + n * both L.x R.x := by
  rw [A_step]
  have e := L.E_le (h L.S R) (h L.F R)
  rw [L.E_mul, L.E_both] at e
  exact add_le_add_right e _

lemma V_upper : V L R n ≤ n * both L.x R.x := by
  induction n generalizing L R with
  | zero => simp [V_zero]
  | succ n ih =>
    apply max_le
    · have h := A_bound L R n ih
      rw [Nat.cast_succ]; linarith [L.x_le_both R]
    · rw [B_step]
      have h := R.E_le (ih L R.S) (ih L R.F)
      rw [both_swap L.x R.S.x, both_swap L.x R.F.x, R.E_mul, R.E_both] at h
      rw [Nat.cast_succ, both_swap L.x]
      linarith [R.x_le_both L]

lemma A_upper : A L R (n+1) ≤ L.x + n * both L.x R.x :=
  A_bound L R n (fun X Y => V_upper X Y n)

end Berry
