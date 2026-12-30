import BerryC.Family

/-!
Verification of the two-pull inequalities and the initial decision
inequalities. The concentration after each update is exact.
-/

noncomputable section
namespace Berry

namespace Fit
variable {L R : Arm} {m : ℝ} (f : Fit L R m)
include f

lemma terminal (Z : Arm) (ha : Z.a = L.a + m) (hb : Z.b = L.b + 1) :
    R.F.x < Z.x ∧ Z.x < R.x ∧ Z.x*(1+Z.S.x-R.x) < R.x := by
  have h : Z.x ≤ m/(m+1) := by
    rw [Arm.x, div_le_div_iff₀ Z.pm (add_pos f.mp zero_lt_one)]
    unfold Arm.mass
    rw [ha, hb]
    linarith [f.ab]
  have hs : Z.S.x ≤ (m+1)/(m+2) := by
    have := f.mp
    rw [Arm.x, div_le_div_iff₀ Z.S.pm (by positivity)]
    rw [Z.sm]
    change (Z.a+1)*(m+2) ≤ (m+1)*(Z.mass+1)
    unfold Arm.mass
    rw [ha, hb]
    linarith [f.ab, L.pb]
  refine ⟨?_, ?_, ?_⟩
  · rw [R.fx, show Z.x = Z.a/Z.mass by rfl, div_lt_div_iff₀ (add_pos R.pm zero_lt_one) Z.pm]
    unfold Arm.mass
    rw [ha, hb]
    linarith [f.cb, f.c, mul_pos L.pa R.pb, L.pa, f.mp]
  · apply h.trans_lt
    rw [show R.x = R.a/R.mass by rfl, div_lt_div_iff₀ (add_pos f.mp zero_lt_one) R.pm]
    unfold Arm.mass
    linarith [f.c, f.mp]
  · apply lt_of_le_of_lt _ f.entry
    have hu : 0 ≤ 1 + Z.S.x - R.x := by linarith [R.xu, Z.S.px]
    apply mul_le_mul h _ hu (div_nonneg f.mp.le (add_pos f.mp zero_lt_one).le)
    linarith

end Fit

variable (L R : Arm) (k : ℕ)

lemma window_fit (f : Fit L R (↑(k+1 : ℕ))) : Window L R k := by
  refine ⟨f.success, f.terminal _ ?_ ?_⟩
  · exact L.many_a (k+1)
  · change (L.many (k+1)).b + 1 = _
    rw [L.many_b]

lemma cont_fit (f : Fit L R (↑(k+1 : ℕ))) : Continue L R (k+3) := by
  have e : (↑(k+3 : ℕ) : ℝ) = ↑(k+1 : ℕ)+2 := by push_cast; ring
  unfold Continue
  rw [e]
  exact ⟨f.mean_balance.le, by linarith [f.d, f.hm]⟩

lemma positive_fit (f : Fit L R (↑(k+1 : ℕ))) :
    (↑(k+3 : ℕ)+1)*R.x < KA L R.x (k+3) := by
  apply lt_of_lt_of_le _ (KA_lower L R.x (k+3))
  rw [show (↑(k+3 : ℕ) : ℝ) = ↑(k+1 : ℕ)+2 by push_cast; ring]
  exact f.positive

end Berry
