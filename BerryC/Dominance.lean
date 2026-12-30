import BerryC.Arms

/-!
A sufficient condition for sampling the right arm exclusively.
The loss-side posterior of R is the restrictive child. A simultaneous
rescaling of its two shape parameters by a factor at least one preserves
the sufficient condition for continuing after the first play of R.
-/

noncomputable section
namespace Berry

variable (L R : Arm) (n : ℕ)

def Dom (L R : Arm) (n : ℕ) := n * R.b * L.x ≤ R.a * (1-L.x)

lemma Dom.A {L R : Arm} {n : ℕ} (h : Dom L R (n+1)) :
    A L R (n+1) ≤ (↑n+1 : ℝ) * R.x := by
  apply (A_upper L R n).trans
  unfold Dom at h
  rw [Nat.cast_succ] at h
  have hp := R.pm
  unfold both Arm.x
  unfold Arm.x at h
  have := L.pm
  field_simp at h ⊢
  unfold Arm.mass at *
  linarith

lemma Dom.S {L R : Arm} {n : ℕ} (h : Dom L R (n+1)) :
    Dom L R.S n := by
  change n * R.b * L.x ≤ (R.a+1) * (1-L.x)
  unfold Dom at h
  rw [Nat.cast_succ] at h
  linarith [L.xb, mul_pos R.pb L.px]

lemma Dom.F {L R : Arm} {n : ℕ} (h : Dom L R (n+1)) (hb : n ≤ R.b) :
    Dom L R.F n := by
  change n * (R.b+1) * L.x ≤ R.a * (1-L.x)
  unfold Dom at h
  rw [Nat.cast_succ] at h
  linarith [mul_le_mul_of_nonneg_right hb L.px.le]

lemma V_eq (h : Dom L R n) (hb : (n : ℝ) ≤ R.b+1) : V L R n = n * R.x := by
  induction n generalizing R with
  | zero => simp [V_zero]
  | succ n ih =>
    rw [Nat.cast_succ] at hb ⊢
    have hs : (n : ℝ) ≤ R.S.b+1 := by change (n : ℝ) ≤ R.b+1; linarith
    have hf : (n : ℝ) ≤ R.F.b+1 := by change (n : ℝ) ≤ R.b+1+1; linarith
    have he : B L R (n+1) = ((n : ℝ)+1) * R.x := by
      rw [B_step, ih R.S h.S hs, ih R.F (h.F (by linarith)) hf, R.E_mul, R.E_x]
      ring
    exact max_eq_right (h.A.trans he.ge) |>.trans he

/-- After a first play of R, each branch continues with R alone. -/
def Continue (L R : Arm) (n : ℕ) :=
  n * (R.b+1) * L.x ≤ R.a * (1-L.x) ∧ (n : ℝ) ≤ R.b+1

lemma B_eq (h : Continue L R n) : B L R (n+1) = ((n : ℝ)+1) * R.x := by
  obtain ⟨h, hb⟩ := h
  have hs : Dom L R.S n := by
    change n * R.b * L.x ≤ (R.a+1) * (1-L.x)
    linarith [L.xb, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) L.px.le]
  have hf : Dom L R.F n := h
  have hb' : (n : ℝ) ≤ R.F.b+1 := by change (n : ℝ) ≤ R.b+1+1; linarith
  rw [B_step, V_eq L R.S n hs hb, V_eq L R.F n hf hb', R.E_mul, R.E_x]
  ring

namespace Arm

variable {t : ℝ} (ht : 1 ≤ t)

def scale (R : Arm) (t : ℝ) (ht : 1 ≤ t) : Arm :=
  ⟨t*R.a, t*R.b, mul_pos (lt_of_lt_of_le zero_lt_one ht) R.pa,
    mul_pos (lt_of_lt_of_le zero_lt_one ht) R.pb⟩

lemma scale_mass : (R.scale t ht).mass = t*R.mass := by simp only [scale, mass]; ring

lemma scale_x : (R.scale t ht).x = R.x := by
  rw [x, scale_mass]
  change t*R.a / (t*R.mass) = _
  rw [mul_div_mul_left _ _ (by linarith : t ≠ 0)]
  rfl

lemma scale_cont (h : Continue L R n) : Continue L (R.scale t ht) n := by
  obtain ⟨h, hb⟩ := h
  have hp : 0 ≤ t-1 := by linarith
  have hn := Nat.cast_nonneg (α := ℝ) n
  constructor
  · change n * (t*R.b+1) * L.x ≤ t*R.a * (1-L.x)
    linarith [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ t),
      mul_nonneg (mul_nonneg hn hp) L.px.le]
  · change (n : ℝ) ≤ t*R.b+1
    linarith [mul_nonneg hp R.pb.le]

end Arm

end Berry
