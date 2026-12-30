import BerryC.Weighted
import BerryC.Statement

/-! Exact Bellman gaps. Each integer identity is evaluated in the Lean kernel.
The lemma Weighted.cert_real transfers it to the real-valued recursion. -/
namespace Evidence

open Weighted Amendment

theorem delta_from_cert (a b c d e f n u v : ℕ)
    (ha : 0 < a) (hc : 0 < c) (he : 0 < e) (hf : 0 < f) (hv : 0 < v)
    (h : cert a b c d e f n u v) :
    delta (a/(e:ℝ)) (b/e) (c/(f:ℝ)) (d/f) n = -((u:ℝ) / v) := by
  rw [← cert_real a b c d e f n u v ha hc he hf hv h, neg_sub]
  rfl

theorem fourBefore : delta (3/30) (8/30) (289/66) (272/66) 4 =
    -(6224/73616279) := by
  simpa only [Nat.cast_ofNat] using delta_from_cert
    3 8 289 272 30 66 4 6224 73616279
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fourAfter : delta (3/30) (8/30) (153/33) (144/33) 4 =
    -(848/58118115) := by
  simpa only [Nat.cast_ofNat] using delta_from_cert
    3 8 153 144 30 33 4 848 58118115
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem strictBefore : delta (6/29) (11/29) (380/29) (722/29) 13 =
    -(3194113830363774835532/21118135759708161669885) := by
  simpa only [Nat.cast_ofNat] using delta_from_cert
    6 11 380 722 29 29 13 3194113830363774835532 21118135759708161669885
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem strictAfter : delta (6/29) (11/29) (390/29) (741/29) 13 =
    -(65519985343473990353/433192528404269982972) := by
  simpa only [Nat.cast_ofNat] using delta_from_cert
    6 11 390 741 29 29 13 65519985343473990353 433192528404269982972
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem equalBefore : delta (45/208) (85/208) (378/26) (714/26) 13 =
    -(17471342047864186928545217545/121487652569327570732384548864) := by
  simpa only [Nat.cast_ofNat] using delta_from_cert
    45 85 378 714 208 26 13 17471342047864186928545217545 121487652569327570732384548864
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem equalAfter : delta (45/208) (85/208) (387/26) (731/26) 13 =
    -(11376641039753622049462868965/79108238882352836755971334144) := by
  simpa only [Nat.cast_ofNat] using delta_from_cert
    45 85 387 731 208 26 13 11376641039753622049462868965 79108238882352836755971334144
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem updateBefore : delta (5/64) (15/64) (517/64) (1551/64) 16 =
    -(3867933029405158244308907/26747990790711138756591616) := by
  simpa only [Nat.cast_ofNat] using delta_from_cert
    5 15 517 1551 64 64 16 3867933029405158244308907 26747990790711138756591616
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem updateAfter : delta (5/64) (15/64) (581/64) (1743/64) 16 =
    -(1050084544091644494938398105/7262116742601705232674062336) := by
  simpa only [Nat.cast_ofNat] using delta_from_cert
    5 15 581 1743 64 64 16 1050084544091644494938398105 7262116742601705232674062336
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem lowerBefore : delta (13/169) (38/169) (1365/169) (4094/169) 16 =
    -(2337601573318890054198979197019082824/15750835714192915116628112427309821355) := by
  simpa only [Nat.cast_ofNat] using delta_from_cert
    13 38 1365 4094 169 169 16 2337601573318890054198979197019082824 15750835714192915116628112427309821355
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem lowerAfter : delta (13/169) (38/169) (1534/169) (4601/169) 16 =
    -(2173502227014981819254564898291625433/14645201576836125661493737383142519680) := by
  simpa only [Nat.cast_ofNat] using delta_from_cert
    13 38 1534 4601 169 169 16 2173502227014981819254564898291625433 14645201576836125661493737383142519680
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

end Evidence
