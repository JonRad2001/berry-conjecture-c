import BerryC.FourOrMore
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
Arbitrarily long integer observation records. We start from a right
prior whose shapes have rational ratio. A sufficiently large multiple
of this ratio works. Adding just one extra loss also works, and makes
the posterior mean strictly smaller.
-/

noncomputable section
namespace Berry

def Margin (L R : Arm) (n : ℕ) :=
  ((n:ℝ)+1)*R.x < L.x + L.E (n*L.S.x) (n*R.x)

def Lattice (R : Arm) :=
  ∃ (q : ℝ) (u v : ℕ), 0 < q ∧ q*R.a = u ∧ q*R.b = v

def Rise (L R T : Arm) (n : ℕ) :=
  Amendment.delta L.a L.b R.a R.b n < Amendment.delta L.a L.b T.a T.b n ∧
  Amendment.delta L.a L.b T.a T.b n < 0

def Records (L R : Arm) (n : ℕ) :=
  ∃ i j : ℕ, 0 < i ∧ 0 < j ∧
    (R.a+i)/(R.a+i+(R.b+j)) = R.x ∧
    (R.a+i)/(R.a+i+(R.b+j+1)) < R.x ∧
    Amendment.delta L.a L.b R.a R.b n < Amendment.delta L.a L.b (R.a+i) (R.b+j) n ∧
    Amendment.delta L.a L.b (R.a+i) (R.b+j) n < 0 ∧
    Amendment.delta L.a L.b R.a R.b n < Amendment.delta L.a L.b (R.a+i) (R.b+j+1) n ∧
    Amendment.delta L.a L.b (R.a+i) (R.b+j+1) n < 0

variable {L R T : Arm} {n : ℕ}

lemma Margin.transfer (h : Margin L R n) (hx : T.x ≤ R.x) :
    ((n:ℝ)+1)*T.x < KA L T.x n := by
  apply lt_of_lt_of_le _ (KA_lower L T.x n)
  unfold Margin Arm.E at *
  linarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) L.px.le)
    (sub_nonneg.mpr hx)]

lemma rise_of_close (hc : Continue L R n) (hp : Margin L R n) (ht : Continue L T n)
    (hx : T.x ≤ R.x) {e : ℝ} (he : 0 < e) (hm : (n:ℝ) ≤ e*T.mass)
    (hl : R.x - e ≤ T.x) (hd : KA L R.x n + (2*n+1)*e < A L R (n+1)) :
    Rise L R T (n+1) := by
  have cap : Cap T R.x e n := add_le_add hx ((div_le_iff₀ T.pm).2 hm)
  have hA := A_approx L T R.x e n he.le cap
  have hh := (hp.transfer hx).trans_le (KA_below L T n)
  change B L R (n+1) - A L R (n+1) < B L T (n+1) - A L T (n+1) ∧
    B L T (n+1) - A L T (n+1) < 0
  rw [B_eq L R n hc, B_eq L T n ht]
  refine ⟨?_, sub_neg.mpr hh⟩
  linarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (n:ℝ)+1)]

lemma continue_extra (hc : Continue L R n) {t : ℝ} (ht : 2 ≤ t) :
    Continue L (R.scale t (by linarith)).F n := by
  obtain ⟨h, hb⟩ := hc
  constructor
  · change n * (t*R.b+1+1) * L.x ≤ t*R.a * (1-L.x)
    linarith [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ t),
      mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
        (by linarith : 0 ≤ t-2)) L.px.le]
  · change (n:ℝ) ≤ t*R.b+1+1
    linarith [mul_pos (by linarith : 0 < t-1) R.pb]

lemma Arm.after_loss (T : Arm) {e : ℝ} (he : 0 < e) (hm : 1 ≤ e*T.mass) :
    T.x - e ≤ T.F.x := by
  have hh : T.x - T.F.x = T.x/(T.mass+1) := by
    rw [T.fx, Arm.x]
    have := T.pm
    field_simp
    ring
  have h : T.x/(T.mass+1) ≤ e :=
    (div_le_iff₀ (add_pos T.pm zero_lt_one)).2 (by linarith [T.xu])
  linarith

lemma Lattice.large (h : Lattice R) {e : ℝ} (he : 0 < e) (n : ℕ) :
    ∃ (t : ℝ) (i j : ℕ), 2 ≤ t ∧ 0 < i ∧ 0 < j ∧
      t*R.a = R.a + i ∧ t*R.b = R.b + j ∧ (n:ℝ)+1 ≤ e*(t*R.mass) := by
  obtain ⟨q,u,v,hq,hu,hv⟩ := h
  have hp := R.pm
  obtain ⟨k, hk⟩ := exists_nat_gt ((1 + ((n:ℝ)+1)/(e*R.mass))/q)
  have hm := (div_lt_iff₀ hq).1 hk
  have hn : 0 < ((n:ℝ)+1)/(e*R.mass) := by positivity
  have ht : 2 ≤ 1+k*q := by linarith
  have hi : (1+k*q)*R.a = R.a + ↑(k*u) := by rw [Nat.cast_mul, ← hu]; ring
  have hj : (1+k*q)*R.b = R.b + ↑(k*v) := by rw [Nat.cast_mul, ← hv]; ring
  refine ⟨1+k*q, k*u, k*v, ht, ?_, ?_, hi, hj, ?_⟩
  · have hh : (0:ℝ) < ↑(k*u) := by
      linarith [lt_mul_of_one_lt_left R.pa (by linarith : 1 < 1+k*q)]
    exact_mod_cast hh
  · have hh : (0:ℝ) < ↑(k*v) := by
      linarith [lt_mul_of_one_lt_left R.pb (by linarith : 1 < 1+k*q)]
    exact_mod_cast hh
  · have hh : ((n:ℝ)+1)/(e*R.mass) ≤ 1+k*q := by linarith
    linarith [(div_le_iff₀ (mul_pos he hp)).1 hh]

lemma make_records (hc : Continue L R n) (hp : Margin L R n)
    (hs : KA L R.x n < A L R (n+1)) (h : Lattice R) : Records L R (n+1) := by
  let e := (A L R (n+1) - KA L R.x n) / (2*n+2)
  have hn : (0:ℝ) < 2*n+2 := by positivity
  have he : 0 < e := div_pos (sub_pos.mpr hs) hn
  have hd : KA L R.x n + (2*n+1)*e < A L R (n+1) := by
    have hh : e*(2*n+2) = A L R (n+1) - KA L R.x n := div_mul_cancel₀ _ hn.ne'
    linarith
  obtain ⟨t,i,j,ht,hi,hj,ha,hb,hm⟩ := h.large he n
  have ht' : 1 ≤ t := by linarith
  let T := R.scale t ht'
  have heq : T.x = R.x := R.scale_x ht'
  have hu : (n:ℝ)+1 ≤ e*T.mass := by rw [show T.mass = t*R.mass from R.scale_mass ht']; exact hm
  have h1 : Rise L R T (n+1) :=
    rise_of_close hc hp (Arm.scale_cont L R n ht' hc) heq.le he (by linarith) (by linarith) hd
  have hly : R.x - e ≤ T.F.x := by
    rw [← heq]
    exact T.after_loss he (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h2 : Rise L R T.F (n+1) :=
    rise_of_close hc hp (continue_extra hc ht) (T.xf.le.trans heq.le) he
      (by rw [T.fm]; linarith) hly hd
  refine ⟨i,j,hi,hj,?_⟩
  rw [← ha, ← hb]
  exact ⟨heq,T.xf.trans_eq heq,h1.1,h1.2,h2⟩

lemma fit_lattice (k : ℕ) (f : Fit L R (↑(k+1 : ℕ))) : Lattice R := by
  refine ⟨16,(k+1)*(24*(k+1)+47),24*(k+1)+32,by norm_num,?_,?_⟩
  · rw [f.c,f.d]; push_cast; ring
  · rw [f.d]; push_cast; ring

lemma fit_margin (k : ℕ) (f : Fit L R (↑(k+1 : ℕ))) : Margin L R (k+3) := by
  rw [Margin, show (↑(k+3 : ℕ) : ℝ) = ↑(k+1 : ℕ)+2 by push_cast; ring]
  exact f.positive

/-- At every n ≥ 4, both integer observation records work. -/
theorem records_all (n : ℕ) (hn : 4 ≤ n) : ∃ L R : Arm, Records L R n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 4 k]
  obtain ⟨L, R, f⟩ := fit_exists (↑(k+1 : ℕ)) (by simp)
  exact ⟨L, R, make_records (cont_fit L R k f) (fit_margin k f)
    (KA_strict L R k (window_fit L R k f)) (fit_lattice k f)⟩

end Berry
