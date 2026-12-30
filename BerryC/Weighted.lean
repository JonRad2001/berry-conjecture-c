import BerryC.Choices
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Weight both forced values by a common denominator. This avoids
division in the finite certificates and allows computation in the kernel.
-/

namespace Weighted

/-- Rising total weight for n observations of an arm with current
scaled mass m and unit increment e. -/
def rise (m e : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => rise m e n * (m + e*n)

def den (a b c d e f n : Nat) := rise (a+b) e n * rise (c+d) f n

/-- Integers tracking the two forced values on one common denominator. -/
def score (a b c d e f : Nat) : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 =>
      let best := fun p : Nat × Nat => max p.1 p.2
      ((a * (den (a+e) b c d e f n + best (score (a+e) b c d e f n)) +
        b * best (score a (b+e) c d e f n)) * (c+d+f*n),
       (c * (den a b (c+f) d e f n + best (score a b (c+f) d e f n)) +
        d * best (score a b c (d+f) e f n)) * (a+b+e*n))

def cert (a b c d e f n u v : Nat) : Prop :=
  (score a b c d e f n).1 * v =
  (score a b c d e f n).2 * v + den a b c d e f n * u

instance (a b c d e f n u v : Nat) : Decidable (cert a b c d e f n u v) :=
  by unfold cert; infer_instance


theorem rise_head (m e n : ℕ) : rise m e (n+1) = m * rise (m+e) e n := by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    rw [rise, ih, rise]
    ring

theorem den_pos {a b c d e f : ℕ} (ha : 0 < a) (hc : 0 < c) (n : ℕ) :
    0 < den a b c d e f n := by
  have pos (m e : ℕ) (hm : 0 < m) (k : ℕ) : 0 < rise m e k := by
    induction k with
    | zero => exact Nat.zero_lt_one
    | succ k ih => rw [rise]; exact Nat.mul_pos ih (by omega)
  exact Nat.mul_pos (pos _ _ (by omega) _) (pos _ _ (by omega) _)

theorem den_left (a b c d e f n : ℕ) :
    den a b c d e f (n+1) =
      (a+b) * den (a+e) b c d e f n * (c+d+f*n) := by
  unfold den
  rw [rise_head, rise, show a+e+b = a+b+e by omega]
  ring

theorem den_right (a b c d e f n : ℕ) :
    den a b c d e f (n+1) =
      (c+d) * den a b (c+f) d e f n * (a+b+e*n) := by
  unfold den
  rw [rise_head (c+d), rise, show c+f+d = c+d+f by omega]
  ring

noncomputable def play (a b c d e f n : ℕ) :=
  Choices.choices (a/(e:ℝ)) (b/(e:ℝ)) (c/(f:ℝ)) (d/(f:ℝ)) n

noncomputable def best (v : ℝ × ℝ) := max v.1 v.2

theorem scale (a b e : ℕ) (ha : 0 < a) (he : 0 < e) (u v X Y : ℝ) :
    (a * (X + X*u) + b * (X*v)) * Y =
    ((a:ℝ)+b) * X * Y *
      ((a/(e:ℝ) * (1+u) + b/(e:ℝ) * v)/(a/(e:ℝ) + b/(e:ℝ))) := by
  have ea : 0 < (e:ℝ) := by exact_mod_cast he
  have pa : 0 < (a:ℝ) := by exact_mod_cast ha
  have hn : (a:ℝ)+(b:ℝ) ≠ 0 := by positivity
  rw [← add_div]
  field_simp

theorem num_choices (a b c d e f n : ℕ)
    (ha : 0 < a) (hc : 0 < c) (he : 0 < e) (hf : 0 < f) :
    ((score a b c d e f n).1 : ℝ) = den a b c d e f n * (play a b c d e f n).1 ∧
    ((score a b c d e f n).2 : ℝ) = den a b c d e f n * (play a b c d e f n).2 := by
  induction n generalizing a b c d with
  | zero => simp [play, Choices.choices, score]
  | succ n ih =>
    have recMax (i j k l : ℕ) (hi : 0 < i) (hk : 0 < k) :
        ((max (score i j k l e f n).1 (score i j k l e f n).2 : ℕ) : ℝ) =
          den i j k l e f n * best (play i j k l e f n) := by
      rw [Nat.cast_max, (ih i j k l hi hk).1, (ih i j k l hi hk).2]
      exact (mul_max_of_nonneg _ _ (Nat.cast_nonneg _)).symm
    have step (i m : ℕ) (hm : 0 < m) : (i:ℝ)/m + 1 = ((i+m:ℕ):ℝ)/m := by
      rw [Nat.cast_add, add_div, div_self (by positivity : (m:ℝ) ≠ 0)]
    have DL : den a (b+e) c d e f n = den (a+e) b c d e f n := by
      unfold den
      rw [show a+(b+e) = a+e+b by omega]
    have DR : den a b c (d+f) e f n = den a b (c+f) d e f n := by
      unfold den
      rw [show c+(d+f) = c+f+d by omega]
    constructor
    · simp only [score, Nat.cast_add, Nat.cast_mul, recMax (a+e) b c d (by omega) hc,
        recMax a (b+e) c d ha hc, DL, den_left, play, Choices.choices,
        step a e he, step b e he]
      simpa only [play, best, Nat.cast_add] using scale a b e ha he (best (play (a+e) b c d e f n))
        (best (play a (b+e) c d e f n)) (den (a+e) b c d e f n) (c+d+(f:ℝ)*n)
    · simp only [score, Nat.cast_add, Nat.cast_mul, recMax a b (c+f) d ha (by omega),
        recMax a b c (d+f) ha hc, DR, den_right, play, Choices.choices,
        step c f hf, step d f hf]
      simpa only [play, best, Nat.cast_add] using scale c d f hc hf (best (play a b (c+f) d e f n))
        (best (play a b c (d+f) e f n)) (den a b (c+f) d e f n) (a+b+(e:ℝ)*n)

theorem cert_real (a b c d e f n u v : ℕ)
    (ha : 0 < a) (hc : 0 < c) (he : 0 < e) (hf : 0 < f) (hv : 0 < v)
    (h : cert a b c d e f n u v) :
    (play a b c d e f n).1 - (play a b c d e f n).2 = (u:ℝ) / v := by
  unfold cert at h
  have hw := congrArg (fun z : ℕ => (z:ℝ)) h
  simp only [Nat.cast_mul, Nat.cast_add, (num_choices a b c d e f n ha hc he hf).1,
      (num_choices a b c d e f n ha hc he hf).2] at hw
  apply (eq_div_iff (by positivity : (v:ℝ) ≠ 0)).2
  apply mul_left_cancel₀ (show (den a b c d e f n : ℝ) ≠ 0 from
    (Nat.cast_pos.mpr (den_pos ha hc n)).ne')
  linear_combination hw

end Weighted
