import BerryC.StrictGain
import BerryC.Dominance

/-!
Explicit positive priors for every k ≥ 0. Put m = k+1, h = m+2.
R has failure shape d = (3m+4)/2 and success shape c = m(d+15/16).
L has failure shape b = m/(32h(c+d)) and success shape a = cb/(h(d+1)).
No limit in either prior is needed.
-/

noncomputable section
namespace Berry

structure Fit (L R : Arm) (m : ℝ) : Prop where
  hm : 1 ≤ m
  d : R.b = (3*m+4)/2
  c : R.a = m*(R.b+15/16)
  balance : (m+2)*(R.b+1)*L.a = R.a*L.b
  small : (m+2)*R.mass*L.b = m/32

lemma fit_exists (m : ℝ) (hm : 1 ≤ m) : ∃ L R : Arm, Fit L R m := by
  have hp : 0 < m := by linarith
  let d := (3*m+4)/2
  have hd : 0 < d := by unfold d; positivity
  let c := m*(d+15/16)
  have hc : 0 < c := by unfold c; positivity
  let b := m/(32*(m+2)*(c+d))
  have hb : 0 < b := by unfold b; positivity
  let a := c*b/((m+2)*(d+1))
  have ha : 0 < a := by unfold a; positivity
  refine ⟨⟨a,b,ha,hb⟩, ⟨c,d,hc,hd⟩, hm, rfl, rfl, ?_, ?_⟩
  · change (m+2)*(d+1)*(c*b/((m+2)*(d+1))) = c*b
    exact mul_div_cancel₀ _ (by positivity)
  · change (m+2)*(c+d)*(m/(32*(m+2)*(c+d))) = m/32
    field_simp

namespace Fit

variable {L R : Arm} {m : ℝ} (f : Fit L R m)
include f

lemma mp : 0 < m := by linarith [f.hm]

lemma mean_balance : (m+2)*(R.b+1)*L.x = R.a*(1-L.x) := by
  unfold Arm.x
  have := L.pm
  field_simp
  unfold Arm.mass
  linarith [f.balance]

lemma cb : R.a * L.b ≤ m/32 := by
  have h : R.a ≤ (m+2)*R.mass := by
    have := mul_nonneg f.mp.le R.pm.le
    unfold Arm.mass at *
    linarith [R.pa, R.pb]
  exact (mul_le_mul_of_nonneg_right h L.pb.le).trans f.small.le

lemma ab : L.a ≤ m*L.b := by
  have h : R.a ≤ (m+2)*(R.b+1)*m := by
    rw [f.c]
    have := f.mp
    have := R.pb
    nlinarith [mul_nonneg (sq_nonneg m) R.pb.le, mul_pos f.mp R.pb]
  have h' := mul_le_mul_of_nonneg_right h L.pb.le
  have := f.mp
  have := R.pb
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (m+2)*(R.b+1))
  rw [f.balance]
  linarith

lemma slack : (m+2)*R.mass*(1-L.S.x) < R.b-(m+2) := by
  have h : 1-L.S.x ≤ L.b := by
    rw [L.sx]
    have hp := L.pm
    field_simp
    unfold Arm.mass at *
    linarith [mul_nonneg hp.le L.pb.le]
  have := f.mp
  have := R.pm
  have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (m+2)*R.mass)
  linarith [f.small, f.d]

lemma success : R.x < L.S.x := by
  have h : R.mass*(1-L.S.x) < R.b := by
    have h' := mul_pos (add_pos f.mp zero_lt_one) (mul_pos R.pm L.S.xb)
    linarith [f.slack, f.mp]
  rw [show R.x = R.a/R.mass by rfl, div_lt_iff₀ R.pm]
  unfold Arm.mass at *
  linarith

lemma positive :
    (m+2+1)*R.x < L.x + L.E ((m+2)*L.S.x) ((m+2)*R.x) := by
  have h' := mul_lt_mul_of_pos_right f.slack L.px
  have he := f.mean_balance
  unfold Arm.E
  rw [show R.x = R.a/R.mass by rfl]
  have hp := R.pm
  field_simp
  unfold Arm.mass at *
  linarith

lemma entry :
    m/(m+1)*(1+(m+1)/(m+2)-R.x) < R.x := by
  rw [Arm.x]
  have := f.mp
  have := R.pm
  field_simp
  unfold Arm.mass
  rw [f.c, f.d]
  nlinarith [mul_nonneg f.mp.le (sub_nonneg.mpr f.hm)]

end Fit
