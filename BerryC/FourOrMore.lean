import BerryC.FamilyChecks
import BerryC.LargeData

/-!
For each horizon of at least four pulls, the extra sign requirement
in the amendment suggested on p. 897 of D. A. Berry (1972) does not
restore the claimed order, even for beta priors.

The right arm keeps exactly the same mean. Its advantage is strictly
negative both before and after the increase in concentration, and is
strictly larger afterwards. Both beta increments are strictly positive.
-/

namespace Berry

lemma strict_pair (L R : Arm) (n : ℕ) (h : Continue L R n)
    (hp : ((n:ℝ)+1)*R.x < KA L R.x n) (hs : KA L R.x n < A L R (n+1)) :
    ∃ (t : ℝ) (ht : 1 ≤ t),
      let T := R.scale t ht
      R.a < T.a ∧ R.b < T.b ∧ T.x = R.x ∧
      Amendment.delta L.a L.b R.a R.b (n+1) < Amendment.delta L.a L.b T.a T.b (n+1) ∧
      Amendment.delta L.a L.b T.a T.b (n+1) < 0 := by
  obtain ⟨t, ht, hdrop⟩ := scale_drop L R n hs
  have ht' : 1 < t := by
    rcases ht.eq_or_lt with he | he
    · subst t
      have hR : R.scale 1 ht = R := by simp [Arm.scale]
      rw [hR] at hdrop
      exact False.elim (lt_irrefl _ hdrop)
    · exact he
  let T := R.scale t ht
  have hm : T.x = R.x := R.scale_x ht
  have hB := B_eq L R n h
  have hB' : B L T (n+1) = ((n:ℝ)+1)*R.x := by
    rw [B_eq L T n (Arm.scale_cont L R n ht h), hm]
  have hA := KA_below L T n
  rw [hm] at hA
  refine ⟨t, ht, ?_, ?_, hm, ?_, ?_⟩
  · exact lt_mul_of_one_lt_left R.pa ht'
  · exact lt_mul_of_one_lt_left R.pb ht'
  · change B L R (n+1) - A L R (n+1) < B L T (n+1) - A L T (n+1)
    rw [hB, hB']
    exact sub_lt_sub_left hdrop _
  · change B L T (n+1) - A L T (n+1) < 0
    rw [hB']
    exact sub_neg.mpr (hp.trans_le hA)

/-- Strong witness. The sign condition is strict and the means coincide. -/
theorem witnesses (n : ℕ) (hn : 4 ≤ n) :
    ∃ a b c d i j : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < i ∧ 0 < j ∧
      (c+i)/(c+i+(d+j)) = c/(c+d) ∧
      Amendment.delta a b c d n < Amendment.delta a b (c+i) (d+j) n ∧
      Amendment.delta a b (c+i) (d+j) n < 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 4 k]
  obtain ⟨L, R, f⟩ := fit_exists (↑(k+1 : ℕ)) (by simp)
  obtain ⟨t, ht, h1, h2, h3, h4, h5⟩ := strict_pair L R (k+3) (cont_fit L R k f)
    (positive_fit L R k f) (KA_strict L R k (window_fit L R k f))
  let T := R.scale t ht
  refine ⟨L.a,L.b,R.a,R.b,T.a-R.a,T.b-R.b,L.pa,L.pb,R.pa,R.pb,sub_pos.mpr h1,
    sub_pos.mpr h2, ?_⟩
  rw [show R.a + (T.a - R.a) = T.a by ring, show R.b + (T.b - R.b) = T.b by ring]
  exact ⟨h3, h4, h5⟩

end Berry

/-- The proposed amendment to Berry's Conjecture C fails at every n ≥ 4. -/
theorem bad_all (n : ℕ) (hn : 4 ≤ n) : ¬ Amendment.RevisedC n := by
  obtain ⟨a,b,c,d,i,j,ha,hb,hc,hd,hi,hj,he,hlt,hs⟩ := Berry.witnesses n hn
  intro h
  exact hlt.not_ge (h a b c d i j ha hb hc hd hi.le hj.le he.le hs.le)
