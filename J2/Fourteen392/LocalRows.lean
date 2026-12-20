module

public import J2.Fourteen392.Mix

/-! # 两处线性局部方程在特征二十九下的系数

由 tools/certificates/generate392_local.py 从 Laws.lean 生成。
-/

@[expose] public section
noncomputable section
namespace J2.Fourteen392.Place
open Check.Lanes.Quotient

variable {K R : Type*} [Field K] {x : K} {c : Plan}

def localW [Add R] [Mul R] [NatCast R] [Pow R ℕ] (z t : R) (a : Row R) : ℕ → R
  | 0 => (num 9 + num 2*z + num 16*z^2 + num 8*z^3)*t
  | 1 => (num 7 + num 8*z + num 6*z^2 + num 3*z^3)*a 1*t
  | _ => num 0

set_option maxHeartbeats 2400000 in
theorem read_w [CharP K 29] {z J t d : K} {a w u : Row K}
    (hg : LinearJet z J t d a w u) (n : ℕ) (hn : n ≤ 1) :
    w n = localW z t a n := by
  have hp := CharP.cast_eq_zero K 29
  norm_num at hp
  interval_cases n
  · have he := hg.first 0 (by decide)
    norm_num [wDiv,wLaw,localW,num] at he ⊢
    linear_combination 11*he + (-3*w 0 +
      (27 + 17*z + 4*z^2 + 2*z^3)*t)*hp
  · have he := hg.first 1 (by decide)
    norm_num [wDiv,wLaw,localW,num] at he ⊢
    linear_combination 17*he + (-75*w 1 +
      (1477 + 923*z + 246*z^2 + 123*z^3)*a 1*t)*hp

theorem mix_w {v T : Row K} {t : K}
    (z : K) (a : Row K) (ht : Mix v T t)
    (n : ℕ) (hn : n ≤ 1) :
    Mix v (fun j => localW z (T j) a n) (localW z t a n) := by
  interval_cases n
  · exact ht.scale ((num 9 + num 2*z + num 16*z^2 + num 8*z^3))
  · exact ht.scale ((num 7 + num 8*z + num 6*z^2 + num 3*z^3)*a 1)

theorem rep_w [CharP K 29] {Z T : Elem c} {z t : K}
    {A : Row (Elem c)} {a : Row K}
    (h : Sound c x) (hz : Rep x Z z) (ht : Rep x T t) (ha : OnRow x A a)
    (n : ℕ) (hn : n ≤ 1) :
    Rep x (localW Z T A n) (localW z t a n) := by
  unfold OnRow at ha
  interval_cases n <;> simp only [localW] <;>
    with_reducible repeat' first | assumption | apply ha | apply Rep.nat | apply Rep.mul | apply Rep.add | apply Rep.pow

def localU [Add R] [Mul R] [NatCast R] [Pow R ℕ] (z t : R) (a : Row R) (w : Row R) (d : R) : ℕ → R
  | 0 => (num 5 + num 19*z^2 + num 15*z^3)*t
  | 1 => (num 20 + num 18*z^2 + num 2*z^3)*a 1*t
  | 2 => (num 10 + num 24*z + num 26*z^2 + num 26*z^3)*w 2 +
      (num 24 + num 28*z + num 25*z^2 + num 19*z^3)*a 2*t +
      (num 28 + num 24*z + num 19*z^2 + num 22*z^3)*a 1^2*t
  | 3 => (num 28 + num 15*z + num 9*z^2 + num 9*z^3)*w 3 +
      (num 24 + num 15*z + num 17*z^2 + num 26*z^3)*a 3*t +
      (num 11 + num 9*z + num 17*z^2 + num 17*z^3)*a 1*w 2 +
      (num 14 + num 1*z^2 + num 13*z^3)*a 1*a 2*t +
      (num 23 + num 5*z + num 24*z^2 + num 15*z^3)*a 1^3*t
  | 4 => (num 10 + num 24*z + num 28*z^2 + num 4*z^3)*d +
      (num 23 + num 3*z + num 25*z^2 + num 25*z^3)*w 4 +
      (num 11*z + num 9*z^2 + num 3*z^3)*a 4*t +
      (num 12 + num 23*z + num 8*z^2 + num 8*z^3)*a 1*w 3 +
      (num 21 + num 4*z + num 14*z^2 + num 14*z^3)*a 2*w 2 +
      (num 17 + num 2*z + num 23*z^2 + num 12*z^3)*a 1*a 3*t +
      (num 1 + num 3*z + num 11*z^2 + num 17*z^3)*a 2^2*t +
      (num 11 + num 9*z + num 17*z^2 + num 17*z^3)*a 1^2*w 2 +
      (num 28 + num 16*z + num 23*z^2 + num 4*z^3)*a 1^2*a 2*t +
      (num 20 + num 10*z + num 13*z^2 + num 10*z^3)*a 1^4*t
  | _ => num 0

set_option maxHeartbeats 2400000 in
theorem read_u [CharP K 29] {z J t d : K} {a w u : Row K}
    (hg : LinearJet z J t d a w u) (n : ℕ) (hn : n ≤ 4) :
    u n = localU z t a w d n := by
  have hp := CharP.cast_eq_zero K 29
  norm_num at hp
  interval_cases n
  · have he := hg.ratio 0 (by decide)
    norm_num [uDiv,uLaw,localU,num] at he ⊢
    linear_combination 4*he + (-11*u 0 +
      (23 - 12*z + 1*z^2 - 3*z^3)*t)*hp
  · have he := hg.ratio 1 (by decide)
    norm_num [uDiv,uLaw,localU,num] at he ⊢
    linear_combination 22*he + (-971*u 1 +
      (-2932 + 1518*z - 210*z^2 + 314*z^3)*a 1*t)*hp
  · have he := hg.ratio 2 (by decide)
    norm_num [uDiv,uLaw,localU,num] at he ⊢
    linear_combination 9*he + (-44491*u 2 +
      (-6674 - 28920*z - 4450*z^2 - 4450*z^3)*w 2 +
      (-204024 + 313780*z + 10963*z^2 + 55057*z^3)*a 2*t +
      (136444 + 58335*z + 25573*z^2 + 5956*z^3)*a 1^2*t)*hp
  · have he := hg.ratio 3 (by decide)
    norm_num [uDiv,uLaw,localU,num] at he ⊢
    linear_combination 6*he + (-474571*u 3 +
      (-81356 - 352539*z - 54237*z^2 - 54237*z^3)*w 3 +
      (-2422008 + 3720933*z + 129659*z^2 + 652958*z^3)*a 3*t +
      (286649 + 1242147*z + 191099*z^2 + 191099*z^3)*a 1*w 2 +
      (5703962 - 8765952*z - 305717*z^2 - 1538225*z^3)*a 1*a 2*t +
      (-799507 - 5020615*z - 723936*z^2 - 781215*z^3)*a 1^3*t)*hp
  · have he := hg.ratio 4 (by decide)
    norm_num [uDiv,uLaw,localU,num] at he ⊢
    linear_combination 5*he + (-28502736331*u 4 +
      (894724590 + 1383058184*z + 13287988*z^2 + 139523884*z^3)*d +
      (-5700547267 - 24702371487*z - 3800364845*z^2 - 3800364845*z^3)*w 4 +
      (-165315870720 + 251536648121*z + 8550820899*z^2 + 44179241313*z^3)*a 4*t +
      (20257301892 + 87781641533*z + 13504867928*z^2 + 13504867928*z^3)*a 1*w 3 +
      (19951915431 + 86458300204*z + 13301276954*z^2 + 13301276954*z^3)*a 2*w 2 +
      (393032374907 - 599091889258*z - 20460892867*z^2 - 105205635708*z^3)*a 1*a 3*t +
      (283224128971 - 657148036767*z - 42405091399*z^2 - 111771444613*z^3)*a 2^2*t +
      (-45884315719 - 198832034781*z - 30589543813*z^2 - 30589543813*z^3)*a 1^2*w 2 +
      (-558491395532 + 573895915696*z - 4962529987*z^2 + 105246990124*z^3)*a 1^2*a 2*t +
      (-61672569580 + 892309864135*z + 101161967803*z^2 + 143845072060*z^3)*a 1^4*t)*hp

theorem mix_u {v T : Row K} {t : K} {D : Row K} {d : K} {W : Table K} {w : Row K}
    (z : K) (a : Row K) (ht : Mix v T t) (hw : ∀ i, Mix v (fun j => W j i) (w i)) (hd : Mix v D d)
    (n : ℕ) (hn : n ≤ 4) :
    Mix v (fun j => localU z (T j) a (W j) (D j) n) (localU z t a w d n) := by
  interval_cases n
  · exact ht.scale ((num 5 + num 19*z^2 + num 15*z^3))
  · exact ht.scale ((num 20 + num 18*z^2 + num 2*z^3)*a 1)
  · exact (((hw 2).scale ((num 10 + num 24*z + num 26*z^2 + num 26*z^3))).add (ht.scale ((num 24 + num 28*z + num 25*z^2 + num 19*z^3)*a 2))).add (ht.scale ((num 28 + num 24*z + num 19*z^2 + num 22*z^3)*a 1^2))
  · exact (((((hw 3).scale ((num 28 + num 15*z + num 9*z^2 + num 9*z^3))).add (ht.scale ((num 24 + num 15*z + num 17*z^2 + num 26*z^3)*a 3))).add ((hw 2).scale ((num 11 + num 9*z + num 17*z^2 + num 17*z^3)*a 1))).add (ht.scale ((num 14 + num 1*z^2 + num 13*z^3)*a 1*a 2))).add (ht.scale ((num 23 + num 5*z + num 24*z^2 + num 15*z^3)*a 1^3))
  · exact (((((((((hd.scale ((num 10 + num 24*z + num 28*z^2 + num 4*z^3))).add ((hw 4).scale ((num 23 + num 3*z + num 25*z^2 + num 25*z^3)))).add (ht.scale ((num 11*z + num 9*z^2 + num 3*z^3)*a 4))).add ((hw 3).scale ((num 12 + num 23*z + num 8*z^2 + num 8*z^3)*a 1))).add ((hw 2).scale ((num 21 + num 4*z + num 14*z^2 + num 14*z^3)*a 2))).add (ht.scale ((num 17 + num 2*z + num 23*z^2 + num 12*z^3)*a 1*a 3))).add (ht.scale ((num 1 + num 3*z + num 11*z^2 + num 17*z^3)*a 2^2))).add ((hw 2).scale ((num 11 + num 9*z + num 17*z^2 + num 17*z^3)*a 1^2))).add (ht.scale ((num 28 + num 16*z + num 23*z^2 + num 4*z^3)*a 1^2*a 2))).add (ht.scale ((num 20 + num 10*z + num 13*z^2 + num 10*z^3)*a 1^4))

theorem rep_u [CharP K 29] {Z T : Elem c} {z t : K}
    {A : Row (Elem c)} {a : Row K} {W : Row (Elem c)} {w : Row K} {D : Elem c} {d : K}
    (h : Sound c x) (hz : Rep x Z z) (ht : Rep x T t) (ha : OnRow x A a) (hw : OnRow x W w) (hd : Rep x D d)
    (n : ℕ) (hn : n ≤ 4) :
    Rep x (localU Z T A W D n) (localU z t a w d n) := by
  unfold OnRow at ha hw
  interval_cases n <;> simp only [localU] <;>
    with_reducible repeat' first | assumption | apply ha | apply hw | apply Rep.nat | apply Rep.mul | apply Rep.add | apply Rep.pow

end J2.Fourteen392.Place
