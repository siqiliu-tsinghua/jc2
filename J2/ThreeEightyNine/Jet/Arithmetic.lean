module

public import J2.ThreeEightyNine.Jet.Data
public import J2.Check.Wide.Poly

/-! # Encoding the normalized sites and the derivative of the interpolant -/

@[expose] public section
namespace J2.ThreeEightyNine.Jet
open Polynomial Eightfold.Mother Check.Wide

def minus (a : Expr) := scale 1 (lit 1788) a
def subE (a b : Expr) := merge a (minus b)
def powE (a : Expr) : ℕ → Expr
  | 0 => num 1
  | i+1 => mul (powE a i) a

abbrev validEq (r : Rules) (a b : Expr) := check 1789 r (subE a b)

variable {K : Type*} [Field K] [CharP K 1789] {σ : ℕ → K} {t u v z : K}
  {a b c : Expr} {r : Rules} {n : ℕ}

theorem minus_ok (h : Means σ t a u) : Means σ t (minus a) (-u) :=
  h.neg (p:=1789) (by decide)

theorem sub_ok (ha : Means σ t a u) (hb : Means σ t b v) :
    Means σ t (subE a b) (u-v) := by
  rw [sub_eq_add_neg]
  exact ha.add (minus_ok hb)

omit [CharP K 1789] in
theorem pow_ok (h : Means σ t a u) (n : ℕ) : Means σ t (powE a n) (u^n) := by
  induction n with
  | zero => simpa [powE] using Means.num σ t 1
  | succ n ih => rw [powE,pow_succ]; exact ih.prod h

theorem by_check (hr : Valid σ t r) (ha : Means σ t a u) (hb : Means σ t b v)
    (he : validEq r a b = true) : u = v :=
  ha.eq hb hr (by decide : 0 < 1789) (by decide) he

theorem recode {s : Codes} (hr : Valid σ t r) (ha : Means σ t a u)
    (he : validEq r (load s) a = true) : Means σ t (load s) u := by
  obtain ⟨v,hv⟩ := load_ok σ t s
  rw [← by_check hr hv ha he]
  exact hv

def legE := subE (num 1) (powE arg 2)
def armE := mul (num 2) arg
def denE := merge (num 1) (powE arg 2)
def discE := mul (mul legE armE) denE
def midE := powE denE 2
def lastE := merge (subE (num 1) (mul (num 2) (powE arg 2))) (powE arg 4)
def leadE (m : ℕ) := subE (merge legE armE) (mul (num m) denE)
def slopeE (m : ℕ) (x : Expr) :=
  merge (subE (subE (mul (mul (num 2) x) (leadE m)) (mul armE (merge midE lastE)))
    (mul legE lastE)) (mul (mul (num m) denE) midE)

def discSix : Codes :=
  [(1,139984046386287447946629086878277574146464722863245262442111262615144099191024384548690283573855387648)]

def discNine := mul (load discSix) (powE discE 3)
def discThirty := powE (load discSix) 5

section
variable (σ : ℕ → K) (t : K)

theorem leg_ok : Means σ t legE (leg t) := by
  simpa [leg,legE] using sub_ok (Means.num σ t 1) (pow_ok (.arg σ t) 2)

omit [CharP K 1789] in
theorem arm_ok : Means σ t armE (arm t) := by
  simpa [arm,armE] using (Means.num σ t 2).prod (.arg σ t)

omit [CharP K 1789] in
theorem den_ok : Means σ t denE (den t) := by
  simpa [den,denE] using (Means.num σ t 1).add (pow_ok (.arg σ t) 2)

theorem disc_ok : Means σ t discE (disc t) :=
  ((leg_ok σ t).prod (arm_ok σ t)).prod (den_ok σ t)

omit [CharP K 1789] in
theorem mid_ok : Means σ t midE (middle t) := pow_ok (den_ok σ t) 2

theorem last_ok : Means σ t lastE (last t) := by
  have h := (sub_ok (Means.num σ t 1) ((Means.num σ t 2).prod
    (pow_ok (.arg σ t) 2))).add (pow_ok (.arg σ t) 4)
  norm_num at h
  rw [show last t = 1-2*t^2+t^4 by unfold last leg; ring]
  exact h

theorem lead_ok (m : ℕ) : Means σ t (leadE m) (lead m t) :=
  sub_ok ((leg_ok σ t).add (arm_ok σ t)) ((Means.num σ t m).prod (den_ok σ t))

theorem disc_six : Means σ t (load discSix) (disc t^6) :=
  recode (valid_nil σ t) (pow_ok (disc_ok σ t) 6) (by decide +kernel)

theorem disc_nine : Means σ t discNine (disc t^9) := by
  rw [show 9 = 6+3 by decide,pow_add]
  exact (disc_six σ t).prod (pow_ok (disc_ok σ t) 3)

theorem disc_thirty : Means σ t discThirty (disc t^30) := by
  rw [show 30 = 6*5 by decide,pow_mul]
  exact pow_ok (disc_six σ t) 5

end

theorem slope_ok (m : ℕ) (h : Means σ t a u) :
    Means σ t (slopeE m a) (slope m t u) := by
  have hh := (sub_ok (sub_ok (((Means.num σ t 2).prod h).prod (lead_ok σ t m))
    ((arm_ok σ t).prod ((mid_ok σ t).add (last_ok σ t)))) ((leg_ok σ t).prod (last_ok σ t))).add
    (((Means.num σ t m).prod (den_ok σ t)).prod (mid_ok σ t))
  simpa [slopeE,slope] using hh

end J2.ThreeEightyNine.Jet
