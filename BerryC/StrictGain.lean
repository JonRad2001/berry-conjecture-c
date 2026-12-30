import BerryC.KnownArm

/-!
Strict gain from an uncertain alternative. It suffices to find a single
state at which the last two pulls allow a return to the left arm after
a right loss. Propagate this gain back along the left successes which
a fixed alternative would elicit.
-/

noncomputable section
namespace Berry

variable (L R : Arm)

lemma K_two (h : L.x < R.x) (h' : L.x*(1+L.S.x-R.x) < R.x) :
    K L R.x 2 = 2*R.x := by
  rw [K_step, KA, K_one, K_one, max_eq_right (L.xf.trans h).le]
  norm_num
  unfold Arm.E
  rcases le_total L.S.x R.x with hu | hu
  · rw [max_eq_right hu]; linarith
  · rw [max_eq_left hu]; linarith

lemma V_two (h : R.F.x < L.x) : 2*R.x < V L R 2 := by
  apply lt_of_lt_of_le _ (B_le L R 2)
  rw [B_step]
  have hs : R.S.x ≤ V L R.S 1 := by simpa using V_lower L R.S 1
  have hf : L.x ≤ V L R.F 1 := by
    simpa using (K_x L R.F.x 1).trans (K_below L R.F 1)
  have he := R.E_lt_f hs (h.trans_le hf)
  rw [R.E_x] at he
  linarith

def Arm.many (L : Arm) : ℕ → Arm
  | 0 => L
  | k+1 => L.S.many k

lemma Arm.many_a (k : ℕ) : (L.many k).a = L.a + k := by
  induction k generalizing L with
  | zero => simp [many]
  | succ k ih => rw [many, ih, Nat.cast_succ]; simp only [Arm.S]; ring

lemma Arm.many_b (k : ℕ) : (L.many k).b = L.b := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih => rw [many, ih]; rfl

lemma V_strict (k : ℕ) (h : R.x < L.x)
    (ht : K (L.many k).F R.x 2 < V (L.many k).F R 2) :
    K L R.x (k+3) < V L R (k+3) := by
  induction k generalizing L with
  | zero =>
    rw [K_choose L _ 2 h]
    apply lt_of_lt_of_le _ (A_le L R 3)
    rw [A_step, KA]
    exact add_lt_add_right (L.E_lt_f (K_below L.S R 2) ht) _
  | succ k ih =>
    rw [K_choose L _ (k+3) h]
    apply lt_of_lt_of_le _ (A_le L R (k+4))
    rw [A_step, KA]
    exact add_lt_add_right
      (L.E_lt_s (ih L.S (h.trans L.xs) ht) (K_below L.F R (k+3))) _

/-- Sufficient inequalities for a strict finite gain at the root. -/
def Window (L R : Arm) (k : ℕ) :=
  let Z := (L.many (k+1)).F
  R.x < L.S.x ∧ R.F.x < Z.x ∧ Z.x < R.x ∧ Z.x*(1+Z.S.x-R.x) < R.x

lemma KA_strict (k : ℕ) (h : Window L R k) :
    KA L R.x (k+3) < A L R (k+4) := by
  let Z := (L.many (k+1)).F
  obtain ⟨hs, hz, hz', hz''⟩ := h
  have ht := (K_two Z R hz' hz'').trans_lt (V_two Z R hz)
  rw [KA, A_step]
  exact add_lt_add_right
    (L.E_lt_s (V_strict L.S R k hs ht) (K_below L.F R (k+3))) _

end Berry
