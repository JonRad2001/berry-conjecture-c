import BerryC.Dominance
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

/-!
The amendment suggested by Berry (1972), p. 897, is correct for beta
priors at every horizon of at most three pulls.

D L R n is the advantage of a first pull of L, so the advantage of R in
Berry's notation is its negative. For equal means and more data on R,
positive values of D L R 3 can only grow. The proof compares two closed
forms of the gap and joins them by the intermediate value theorem.
-/

noncomputable section
namespace Berry

def D (L R : Arm) (n : ℕ) : ℝ := A L R n - B L R n
def pos (u : ℝ) : ℝ := max u 0

lemma pos_nonneg (u : ℝ) : 0 ≤ pos u := le_max_right _ _
lemma le_pos (u : ℝ) : u ≤ pos u := le_max_left _ _
lemma pos_mono {u v : ℝ} (h : u ≤ v) : pos u ≤ pos v := max_le_max_right 0 h
lemma pos_of (u : ℝ) (h : 0 ≤ u) : pos u = u := max_eq_left h
lemma pos_zero (u : ℝ) (h : u ≤ 0) : pos u = 0 := max_eq_right h
lemma pos_sub (u v : ℝ) : pos (u-v) = u - v + pos (v-u) := by
  rcases le_total u v with h | h
  · rw [pos_zero _ (by linarith), pos_of _ (by linarith)]; ring
  · rw [pos_of _ (by linarith), pos_zero _ (by linarith)]; ring

/-! ### Exchange identity and monotonicity -/

lemma swap (L R : Arm) (n : ℕ) : A R L n = B L R n ∧ B R L n = A L R n := by
  induction n generalizing L R with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have hV : ∀ L R : Arm, V R L n = V L R n := fun L R => by
      unfold V; rw [(ih L R).1, (ih L R).2, max_comm]
    constructor
    · rw [A_step, B_step, hV L R.S, hV L R.F]
    · rw [A_step, B_step, hV L.S R, hV L.F R]

lemma D_swap (L R : Arm) (n : ℕ) : D R L n = - D L R n := by
  unfold D; rw [(swap L R n).1, (swap L R n).2]; ring

lemma V_left (L R : Arm) (n : ℕ) : V L R n = B L R n + pos (D L R n) := by
  unfold V D pos
  rcases le_total (A L R n) (B L R n) with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]; ring
  · rw [max_eq_left h, max_eq_left (by linarith)]; ring

lemma V_right (L R : Arm) (n : ℕ) : V L R n = A L R n + pos (D R L n) := by
  rw [D_swap]
  unfold V D pos
  rcases le_total (A L R n) (B L R n) with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

lemma D_one (L R : Arm) : D L R 1 = L.x - R.x := by
  unfold D; rw [A_step, B_step]; simp only [V_zero, Arm.E_const]; ring

/-- Compare both choices with playing each arm once and continuing optimally. -/
lemma exchange (L R : Arm) (n : ℕ) :
    D L R (n+2) =
      L.E (pos (D L.S R (n+1))) (pos (D L.F R (n+1))) -
      R.E (pos (D R.S L (n+1))) (pos (D R.F L (n+1))) := by
  have h1 : A L R (n+2) = _ := A_step L R (n+1)
  have h2 : B L R (n+2) = _ := B_step L R (n+1)
  rw [V_left L.S R, V_left L.F R, B_step L.S, B_step L.F] at h1
  rw [V_right L R.S, V_right L R.F, A_step L R.S, A_step L R.F] at h2
  unfold D at *
  rw [h1, h2]
  unfold Arm.E
  ring

/-- T has at least the successes and at most the failures of R. -/
def Better (R T : Arm) : Prop := R.a ≤ T.a ∧ T.b ≤ R.b

lemma Better.x {R T : Arm} (h : Better R T) : R.x ≤ T.x := by
  unfold Arm.x Arm.mass
  rw [div_le_div_iff₀ (add_pos R.pa R.pb) (add_pos T.pa T.pb)]
  linarith [mul_le_mul h.1 h.2 T.pb.le T.pa.le]

lemma Better.S {R T : Arm} (h : Better R T) : Better R.S T.S :=
  ⟨by change R.a+1 ≤ T.a+1; linarith [h.1], h.2⟩
lemma Better.F {R T : Arm} (h : Better R T) : Better R.F T.F :=
  ⟨h.1, by change T.b+1 ≤ R.b+1; linarith [h.2]⟩
lemma Arm.better (R : Arm) : Better R.F R.S :=
  ⟨by change R.a ≤ R.a+1; linarith, by change R.b ≤ R.b+1; linarith⟩
lemma Arm.better_S (R : Arm) : Better R R.S :=
  ⟨by change R.a ≤ R.a+1; linarith, le_rfl⟩
lemma Arm.better_F (R : Arm) : Better R.F R :=
  ⟨le_rfl, by change R.b ≤ R.b+1; linarith⟩

lemma mono (n : ℕ) : ∀ (L R T : Arm), Better R T → D L T n ≤ D L R n := by
  induction n with
  | zero => intro L R T _; simp [D, A, B, Choices.choices]
  | succ n ih =>
    intro L R T h
    rcases n with _ | n
    · rw [D_one, D_one]; linarith [h.x]
    have left : ∀ R T : Arm, Better R T → D R L (n+1) ≤ D T L (n+1) := fun R T h => by
      rw [D_swap L R, D_swap L T]; exact neg_le_neg (ih L R T h)
    rw [exchange, exchange]
    have e1 := L.E_le (pos_mono (ih L.S R T h)) (pos_mono (ih L.F R T h))
    have e2 := R.E_le (pos_mono (left _ _ h.S)) (pos_mono (left _ _ h.F))
    have e3 : R.E (pos (D T.S L (n+1))) (pos (D T.F L (n+1))) ≤
        T.E (pos (D T.S L (n+1))) (pos (D T.F L (n+1))) := by
      unfold Arm.E
      linarith [mul_nonneg (sub_nonneg.2 h.x)
        (sub_nonneg.2 (pos_mono (left _ _ T.better)))]
    linarith

lemma mono_left (n : ℕ) (L R T : Arm) (h : Better R T) : D R L n ≤ D T L n := by
  rw [D_swap L R, D_swap L T]; exact neg_le_neg (mono n L R T h)

/-! ### Mean excess after one or two observations -/

/-- Expected excess over z of the posterior mean after one observation. -/
def W (R : Arm) (z : ℝ) : ℝ := R.E (pos (R.S.x - z)) (pos (R.F.x - z))

lemma D_two (L R : Arm) : D L R 2 = W L R.x - W R L.x := by
  rw [exchange L R 0, D_one, D_one, D_one, D_one]; rfl

lemma W_nonneg (R : Arm) (z : ℝ) : 0 ≤ W R z :=
  add_nonneg (mul_nonneg R.px.le (pos_nonneg _)) (mul_nonneg R.xb.le (pos_nonneg _))

lemma W_success (R : Arm) (z : ℝ) : R.x*(R.S.x - z) ≤ W R z := by
  unfold W Arm.E
  linarith [mul_le_mul_of_nonneg_left (le_pos (R.S.x-z)) R.px.le,
    mul_nonneg R.xb.le (pos_nonneg (R.F.x-z))]

lemma W_mean (R : Arm) (z : ℝ) : R.x - z ≤ W R z := by
  have h := R.E_le (le_pos (R.S.x-z)) (le_pos (R.F.x-z))
  have e := R.E_x
  unfold W
  unfold Arm.E at *
  linarith

lemma W_antitone (R : Arm) {y z : ℝ} (h : y ≤ z) : W R z ≤ W R y :=
  R.E_le (pos_mono (by linarith)) (pos_mono (by linarith))

/-- The three affine pieces bound the excess. -/
lemma W_cases (R : Arm) (z : ℝ) :
    W R z = 0 ∨ (z ≤ R.S.x ∧ W R z = R.x*(R.S.x-z)) ∨ W R z = R.x - z := by
  have e := R.E_x
  have hs := R.xf.trans R.xs
  unfold W
  unfold Arm.E at *
  rcases le_total z R.F.x with h | h
  · right; right
    rw [pos_of _ (by linarith), pos_of _ (by linarith)]; linarith
  rcases le_total z R.S.x with h' | h'
  · right; left
    exact ⟨h', by rw [pos_of _ (by linarith), pos_zero _ (by linarith)]; ring⟩
  · left
    rw [pos_zero _ (by linarith), pos_zero _ (by linarith)]; ring

lemma W_le {R T : Arm} (hx : T.x ≤ R.x) (hs : T.S.x ≤ R.S.x) (z : ℝ) : W T z ≤ W R z := by
  rcases W_cases T z with h | ⟨h', h⟩ | h
  · rw [h]; exact W_nonneg R z
  · rw [h]
    refine le_trans ?_ (W_success R z)
    exact mul_le_mul hx (by linarith) (by linarith) R.px.le
  · rw [h]; linarith [W_mean R z]

/-- T has the same mean as R and at least as much data. -/
def Finer (R T : Arm) : Prop := T.x = R.x ∧ R.mass ≤ T.mass

lemma Arm.a_eq (R : Arm) : R.a = R.x*R.mass := (div_mul_cancel₀ _ R.pm.ne').symm

section finer
variable {R T : Arm} (h : Finer R T)
include h

lemma Finer.s : T.S.x ≤ R.S.x := by
  rw [Arm.sx, Arm.sx, T.a_eq, R.a_eq, h.1,
    div_le_div_iff₀ (by linarith [T.pm]) (by linarith [R.pm])]
  linarith [mul_nonneg R.xb.le (sub_nonneg.2 h.2)]

lemma Finer.f : R.F.x ≤ T.F.x := by
  rw [Arm.fx, Arm.fx, T.a_eq, R.a_eq, h.1,
    div_le_div_iff₀ (by linarith [R.pm]) (by linarith [T.pm])]
  linarith [mul_nonneg R.px.le (sub_nonneg.2 h.2)]

lemma Finer.ss : T.S.S.x ≤ R.S.S.x := by
  rw [T.S.sx, R.S.sx, T.sm, R.sm]
  change (T.a+1+1)/_ ≤ (R.a+1+1)/_
  rw [T.a_eq, R.a_eq, h.1,
    div_le_div_iff₀ (by linarith [T.pm]) (by linarith [R.pm])]
  linarith [mul_nonneg R.xb.le (sub_nonneg.2 h.2)]

lemma Finer.ff : R.F.F.x ≤ T.F.F.x := by
  rw [T.F.fx, R.F.fx, T.fm, R.fm]
  change R.a/_ ≤ T.a/_
  rw [T.a_eq, R.a_eq, h.1,
    div_le_div_iff₀ (by linarith [R.pm]) (by linarith [T.pm])]
  linarith [mul_nonneg R.px.le (sub_nonneg.2 h.2)]

lemma Finer.one (z : ℝ) : W T z ≤ W R z := W_le h.1.le h.s z
lemma Finer.one_S (z : ℝ) : W T.S z ≤ W R.S z := W_le h.s h.ss z

/-- At two pulls the fixed arm gains when the other arm gets more data. -/
lemma Finer.two (L : Arm) : D L R 2 ≤ D L T 2 := by
  rw [D_two, D_two, h.1]; linarith [h.one L.x]

lemma Finer.two_S (L : Arm) : D T.S L 2 ≤ D R.S L 2 := by
  rw [D_two, D_two]; linarith [h.one_S L.x, W_antitone L h.s]

end finer

lemma SF (R : Arm) : R.S.F.x = R.F.S.x := by
  rw [R.S.fx, R.F.sx, R.sm, R.fm]; rfl

/-- Expected excess after two observations. -/
def W2 (R : Arm) (z : ℝ) : ℝ := R.E (W R.S z) (W R.F z)

lemma Finer.both {R T : Arm} (h : Finer R T) (z : ℝ) : W2 T z ≤ W2 R z := by
  have eT := T.E_x
  have eTS := T.S.E_x
  have eTF := T.F.E_x
  have eR := R.E_x
  have eRS := R.S.E_x
  have eRF := R.F.E_x
  have o1 : T.F.F.x < T.F.S.x := T.F.xf.trans T.F.xs
  have o2 : T.S.F.x < T.S.S.x := T.S.xf.trans T.S.xs
  have hT := SF T
  have hR := SF R
  have r1 := mul_nonneg R.px.le (W_nonneg R.S z)
  have r2 := mul_nonneg R.xb.le (W_nonneg R.F z)
  rcases le_total T.S.S.x z with c2 | c2
  · have e : W2 T z = 0 := by
      unfold W2 W Arm.E
      rw [pos_zero _ (by linarith), pos_zero _ (by linarith), pos_zero _ (by linarith),
        pos_zero _ (by linarith)]
      ring
    rw [e]; exact add_nonneg r1 r2
  rcases le_total T.S.F.x z with c1 | c1
  · have e : W2 T z = T.x*(T.S.x*(T.S.S.x-z)) := by
      unfold W2 W Arm.E
      rw [pos_of _ (by linarith), pos_zero (T.S.F.x-z) (by linarith),
        pos_zero _ (by linarith), pos_zero _ (by linarith)]
      ring
    rw [e, h.1]
    have q := mul_le_mul h.s (sub_le_sub_right h.ss z) (by linarith) R.S.px.le
    have q' := mul_le_mul_of_nonneg_left (q.trans (W_success R.S z)) R.px.le
    unfold W2 Arm.E
    linarith
  rcases le_total T.F.F.x z with c0 | c0
  · have e : W2 T z = T.x - z + (1-T.x)*((1-T.F.x)*(z-T.F.F.x)) := by
      unfold W2 W
      unfold Arm.E at *
      rw [pos_of _ (by linarith), pos_of (T.S.F.x-z) (by linarith),
        pos_of (T.F.S.x-z) (by linarith), pos_zero _ (by linarith)]
      linear_combination eT + T.x*eTS + (1-T.x)*eTF
    have q := mul_le_mul (sub_le_sub_left h.f 1) (sub_le_sub_left h.ff z)
      (by linarith) R.F.xb.le
    have q' := mul_le_mul_of_nonneg_left q R.xb.le
    have w1 := mul_le_mul_of_nonneg_left (W_mean R.S z) R.px.le
    have w2 := mul_le_mul_of_nonneg_left (W_success R.F z) R.xb.le
    rw [e, h.1]
    have e' : R.x*(R.S.x - z) + (1-R.x)*(R.F.x*(R.F.S.x-z)) =
        R.x - z + (1-R.x)*((1-R.F.x)*(z-R.F.F.x)) := by
      unfold Arm.E at *
      linear_combination eR + (1-R.x)*eRF
    unfold W2 Arm.E
    linarith
  · have e : W2 T z = T.x - z := by
      unfold W2 W
      unfold Arm.E at *
      rw [pos_of _ (by linarith), pos_of (T.S.F.x-z) (by linarith),
        pos_of (T.F.S.x-z) (by linarith), pos_of _ (by linarith)]
      linear_combination eT + T.x*eTS + (1-T.x)*eTF
    have w := R.E_le (W_mean R.S z) (W_mean R.F z)
    rw [e, h.1]
    unfold W2
    unfold Arm.E at *
    linarith

/-! ### Three pulls -/

/-- For three pulls the arm with the smaller mean and more data is not better. -/
lemma three_equal {R T : Arm} (h : Finer R T) : D T R 3 ≤ 0 := by
  rw [exchange T R 1]
  have h0 : D T R 2 ≤ 0 := by
    rw [D_two, h.1]; linarith [h.one R.x]
  have hf : pos (D T.F R 2) = 0 := pos_zero _ ((mono_left 2 R T.F T T.better_F).trans h0)
  have hz : W T R.S.x = 0 := by
    have := h.s
    have := T.xf.trans T.xs
    unfold W Arm.E
    rw [pos_zero _ (by linarith), pos_zero _ (by linarith)]; ring
  have hs : D T.S R 2 ≤ D R.S T 2 := by
    rw [D_two, D_two, hz, h.1]
    linarith [h.one_S R.x, W_nonneg R T.S.x]
  have a := mul_le_mul_of_nonneg_left (pos_mono hs) R.px.le
  have b := mul_nonneg R.xb.le (pos_nonneg (D R.F T 2))
  change T.E (pos (D T.S R 2)) (pos (D T.F R 2)) - R.E (pos (D R.S T 2)) (pos (D R.F T 2)) ≤ 0
  rw [hf, Arm.E, Arm.E, h.1]
  linarith

lemma three_order (L R : Arm) (hx : L.x ≤ R.x) (hm : R.mass ≤ L.mass) : D L R 3 ≤ 0 := by
  let T : Arm := ⟨R.x*L.mass, (1-R.x)*L.mass, mul_pos R.px L.pm, mul_pos R.xb L.pm⟩
  have m : T.mass = L.mass := by change R.x*L.mass + (1-R.x)*L.mass = _; ring
  have x : T.x = R.x := by
    rw [Arm.x, m]; exact mul_div_cancel_right₀ _ L.pm.ne'
  have b : Better L T := by
    have e := L.a_eq
    have q := mul_le_mul_of_nonneg_right hx L.pm.le
    constructor
    · change L.a ≤ R.x*L.mass; linarith
    · change (1-R.x)*L.mass ≤ L.b
      have : L.b = L.mass - L.a := by unfold Arm.mass; ring
      linarith
  exact (mono_left 3 R L T b).trans (three_equal ⟨x, by rw [m]; exact hm⟩)

/-- If R is still good after a loss, its mean is at least that of L. -/
lemma mean_order (L R : Arm) (h : 0 ≤ D R.F L 2) : L.x ≤ R.x := by
  by_contra hc
  push Not at hc
  rw [D_two] at h
  have w := W_mean L R.F.x
  have hd := R.xf
  rcases W_cases R.F L.x with e | ⟨_, e⟩ | e
  · linarith
  · rw [e] at h
    have k : R.F.x*(1+R.F.S.x) < R.x*(1+R.F.x) := by
      rw [R.F.sx, R.fx, R.fm, Arm.x]
      change R.a/(R.mass+1)*(1+(R.a+1)/(R.mass+1+1)) < _
      have := R.pm
      have := R.pa
      rw [← sub_pos]
      have : R.a/R.mass*(1+R.a/(R.mass+1)) - R.a/(R.mass+1)*(1+(R.a+1)/(R.mass+1+1)) =
          R.a*(2+2*R.a)/(R.mass*(R.mass+1)*(R.mass+2)) := by field_simp; ring
      rw [this]; positivity
    linarith [mul_lt_mul_of_pos_right hc (by linarith [R.F.px] : 0 < 1+R.F.x)]
  · linarith

lemma loss_order (L R : Arm) (h : 0 ≤ D R.F L 2) (h3 : 0 < D L R 3) : L.F.x ≤ R.F.x := by
  by_contra hc
  push Not at hc
  have hx := mean_order L R h
  refine absurd (three_order L R hx ?_) (not_le.2 h3)
  by_contra hm
  push Not at hm
  refine absurd hc (not_lt.2 ?_)
  rw [L.fx, R.fx, L.a_eq, R.a_eq,
    div_le_div_iff₀ (by linarith [L.pm]) (by linarith [R.pm])]
  have q := mul_le_mul hx hm.le L.pm.le R.px.le
  have q' := mul_le_mul_of_nonneg_right hx (mul_nonneg L.pm.le R.pm.le)
  linarith

/-- Closed form used when both posteriors of R are preferred to L. -/
def H (L R : Arm) : ℝ := L.x*W L.S R.x + L.x*(L.S.x - R.x) - W2 R L.x

lemma form (L R : Arm) (hl : L.F.x ≤ R.F.x) (hf : 0 ≤ D R.F L 2) :
    D L R 3 = H L R + L.x*(pos (D L.S R 2) - D L.S R 2) + (1-L.x)*pos (D L.F R 2) := by
  have hs : 0 ≤ D R.S L 2 := hf.trans (mono_left 2 L _ _ R.better)
  have o := R.xf.trans R.xs
  have e : D L R 3 = _ := exchange L R 1
  change D L R 3 = L.E (pos (D L.S R 2)) (pos (D L.F R 2)) -
    R.E (pos (D R.S L 2)) (pos (D R.F L 2)) at e
  rw [pos_of _ hs, pos_of _ hf] at e
  have w1 : W L R.S.x = L.x*pos (L.S.x-R.S.x) := by
    unfold W Arm.E; rw [pos_zero (L.F.x-R.S.x) (by linarith)]; ring
  have w2 : W L R.F.x = L.x*pos (L.S.x-R.F.x) := by
    unfold W Arm.E; rw [pos_zero (L.F.x-R.F.x) (by linarith)]; ring
  have w3 : W R L.S.x = R.E (pos (R.S.x-L.S.x)) (pos (R.F.x-L.S.x)) := rfl
  have ex := R.E_x
  rw [e, H, D_two L.S R, D_two R.S L, D_two R.F L, w1, w2, w3, W2,
    pos_sub L.S.x R.S.x, pos_sub L.S.x R.F.x]
  unfold Arm.E at *
  linear_combination -L.x*ex

lemma three_below {L R T : Arm} (h : Finer R T) (hf : D T.F L 2 ≤ 0) :
    D L R 3 ≤ D L T 3 := by
  have e1 : D L R 3 = L.E (pos (D L.S R 2)) (pos (D L.F R 2)) -
    R.E (pos (D R.S L 2)) (pos (D R.F L 2)) := exchange L R 1
  have e2 : D L T 3 = L.E (pos (D L.S T 2)) (pos (D L.F T 2)) -
    T.E (pos (D T.S L 2)) (pos (D T.F L 2)) := exchange L T 1
  rw [pos_zero _ hf] at e2
  have a := L.E_le (pos_mono (h.two L.S)) (pos_mono (h.two L.F))
  have b := mul_le_mul_of_nonneg_left (pos_mono (h.two_S L)) R.px.le
  have c := mul_nonneg R.xb.le (pos_nonneg (D R.F L 2))
  rw [e1, e2]
  unfold Arm.E at *
  rw [h.1]
  linarith

lemma three_above {L R T : Arm} (h : Finer R T) (hR : 0 ≤ D R.F L 2) (hT : 0 ≤ D T.F L 2)
    (h3 : 0 < D L R 3) : D L R 3 ≤ D L T 3 := by
  have hl := loss_order L R hR h3
  have e1 := form L R hl hR
  have e2 := form L T (hl.trans h.f) hT
  have hLF : D L.F R 2 ≤ 0 := by
    have a := mono_left 2 R L.F L L.better_F
    have b := mono_left 2 L R.F R R.better_F
    rw [D_swap L R] at b
    linarith
  have hLS : 0 ≤ D L.S R 2 := by
    by_contra hc
    push Not at hc
    have e : D L R 3 = L.E (pos (D L.S R 2)) (pos (D L.F R 2)) -
      R.E (pos (D R.S L 2)) (pos (D R.F L 2)) := exchange L R 1
    rw [pos_zero _ hc.le, pos_zero _ hLF, L.E_const] at e
    have := mul_nonneg R.px.le (pos_nonneg (D R.S L 2))
    have := mul_nonneg R.xb.le (pos_nonneg (D R.F L 2))
    unfold Arm.E at e
    linarith
  rw [pos_zero _ hLF, pos_of _ hLS] at e1
  have p1 := mul_nonneg L.px.le (sub_nonneg.2 (le_pos (D L.S T 2)))
  have p2 := mul_nonneg L.xb.le (pos_nonneg (D L.F T 2))
  have hH : H L R ≤ H L T := by
    unfold H; rw [h.1]; linarith [h.both L.x]
  linarith

/-- The gap after a loss of R, along proportional growth of both shapes. -/
def path (L R : Arm) (t : ℝ) : ℝ :=
  let d := t*R.a/(t*R.mass+1)
  d*pos ((t*R.a+1)/(t*R.mass+1+1) - L.x) + (1-d)*pos (t*R.a/(t*R.mass+1+1) - L.x) -
    (L.x*pos (L.S.x-d) + (1-L.x)*pos (L.F.x-d))

lemma path_eq (L R : Arm) {t : ℝ} (ht : 1 ≤ t) : path L R t = D (R.scale t ht).F L 2 := by
  have hd : (R.scale t ht).F.x = t*R.a/(t*R.mass+1) := by
    rw [Arm.fx, Arm.scale_mass]; rfl
  have h1 : (R.scale t ht).F.S.x = (t*R.a+1)/(t*R.mass+1+1) := by
    rw [(R.scale t ht).F.sx, Arm.fm, Arm.scale_mass]; rfl
  have h0 : (R.scale t ht).F.F.x = t*R.a/(t*R.mass+1+1) := by
    rw [(R.scale t ht).F.fx, Arm.fm, Arm.scale_mass]; rfl
  rw [D_two, W, W, Arm.E, Arm.E, h1, h0, hd, path]

lemma path_cont (L R : Arm) (t : ℝ) : ContinuousOn (path L R) (Set.Icc 1 t) := by
  have hm := R.pm
  have hd : ContinuousOn (fun t : ℝ => t*R.a/(t*R.mass+1)) (Set.Icc 1 t) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro s hs
    have : 0 < s := by linarith [hs.1]
    positivity
  have h1 : ContinuousOn (fun t : ℝ => (t*R.a+1)/(t*R.mass+1+1)) (Set.Icc 1 t) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro s hs
    have : 0 < s := by linarith [hs.1]
    positivity
  have h0 : ContinuousOn (fun t : ℝ => t*R.a/(t*R.mass+1+1)) (Set.Icc 1 t) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro s hs
    have : 0 < s := by linarith [hs.1]
    positivity
  have hp : Continuous pos := continuous_id.max continuous_const
  exact ((hd.mul (hp.comp_continuousOn (h1.sub continuousOn_const))).add
    ((continuousOn_const.sub hd).mul (hp.comp_continuousOn (h0.sub continuousOn_const)))).sub
    ((continuousOn_const.mul (hp.comp_continuousOn (continuousOn_const.sub hd))).add
      (continuousOn_const.mul (hp.comp_continuousOn (continuousOn_const.sub hd))))

lemma Arm.scale_finer (R : Arm) {s t : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (h : s ≤ t) :
    Finer (R.scale s hs) (R.scale t ht) :=
  ⟨by rw [Arm.scale_x, Arm.scale_x], by
    rw [Arm.scale_mass, Arm.scale_mass]; exact mul_le_mul_of_nonneg_right h R.pm.le⟩

lemma Arm.scale_one (R : Arm) : R.scale 1 le_rfl = R := by simp [Arm.scale]

/-- More data at the same mean cannot reduce a positive gap at three pulls. -/
theorem three (L R : Arm) {t : ℝ} (ht : 1 ≤ t) (h : 0 < D L R 3) :
    D L R 3 ≤ D L (R.scale t ht) 3 := by
  have f : Finer R (R.scale t ht) := by
    have := R.scale_finer le_rfl ht ht
    rwa [R.scale_one] at this
  rcases le_total (D (R.scale t ht).F L 2) 0 with hT | hT
  · exact three_below f hT
  rcases le_total 0 (D R.F L 2) with hR | hR
  · exact three_above f hR hT h
  have p1 : path L R 1 = D R.F L 2 := by rw [path_eq L R le_rfl, R.scale_one]
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc ht (path_cont L R t)
    (show (0:ℝ) ∈ Set.Icc (path L R 1) (path L R t) by
      rw [p1, path_eq L R ht]; exact ⟨hR, hT⟩)
  rw [path_eq L R hs.1] at e
  have fs : Finer R (R.scale s hs.1) := by
    have := R.scale_finer le_rfl hs.1 hs.1
    rwa [R.scale_one] at this
  have a := three_below fs e.le
  exact a.trans (three_above (R.scale_finer hs.1 ht hs.2) e.ge hT (h.trans_le a))

/-- The same statement for zero to three pulls. -/
theorem small (L R : Arm) {t : ℝ} (ht : 1 ≤ t) {n : ℕ} (hn : n ≤ 3) (h : 0 < D L R n) :
    D L R n ≤ D L (R.scale t ht) n := by
  have f : Finer R (R.scale t ht) := by
    have := R.scale_finer le_rfl ht ht
    rwa [R.scale_one] at this
  interval_cases n
  · simp [D, A, B, Choices.choices]
  · rw [D_one, D_one, f.1]
  · exact f.two L
  · exact three L R ht h

end Berry

open Berry in
/-- The proposed amendment holds for beta priors if there are at most three pulls. -/
theorem good_small (n : ℕ) (hn : n ≤ 3) : Amendment.RevisedC n := by
  intro a b r s i j ha hb hr hs hi hj hm hd
  let L : Arm := ⟨a, b, ha, hb⟩
  let R : Arm := ⟨r, s, hr, hs⟩
  let U : Arm := ⟨r+i, s+j, by linarith, by linarith⟩
  have ht : 1 ≤ 1 + i/r := by linarith [div_nonneg hi hr.le]
  have e : ∀ X Y : Arm, Amendment.delta X.a X.b Y.a Y.b n = - D X Y n := fun X Y => by
    unfold D; rw [neg_sub]; rfl
  have eR : Amendment.delta a b r s n = - D L R n := e L R
  have eU : Amendment.delta a b (r+i) (s+j) n = - D L U n := e L U
  rw [eU] at hd ⊢
  rw [eR]
  rcases le_or_gt (D L R n) 0 with h | h
  · linarith
  have better : Better U (R.scale (1+i/r) ht) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)] at hm
    have hij : i*s ≤ r*j := by linarith
    constructor
    · change r+i ≤ (1+i/r)*r
      rw [add_mul, one_mul, div_mul_cancel₀ _ hr.ne']
    · change (1+i/r)*s ≤ s+j
      have : i/r*s ≤ j := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hr]; linarith
      linarith
  linarith [small L R ht hn h, mono n L _ _ better]
