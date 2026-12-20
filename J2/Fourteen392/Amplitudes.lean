module

public import J2.Fourteen392.CubicNorm

/-! # 将末行条件化成单点或三点上可核验的非零量 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392.Place
open Polynomial Orbit360 Check.Horner Check.Packed Check.Lanes.Quotient


variable {K R : Type*} [Field K] {x : K} {c : Plan}

section
variable [Add R] [Sub R] [Neg R] [Mul R] [NatCast R] [Pow R ℕ]

def Tri.shiftAdd (p : Shape R) (a : R) (q : Tri R) : Tri R :=
  let v := shift p q
  ⟨a+v.i,v.j,v.k⟩

def weight (v : Row R) (r : R) :=
  v 1 + r*(v 2 + r*(v 3 + r*(v 4 + r*v 5)))

def weight3 (p : Shape R) (v : Row R) : Tri R :=
  let q : Tri R := ⟨v 3,v 4,v 5⟩
  Tri.shiftAdd p (v 1) (Tri.shiftAdd p (v 2) q)

def denom3 (p : Shape R) :=
  Tri.product p (Tri.fourth p ⟨num 0,-num 1,num 1⟩) ⟨p.b,num 2*p.a,num 3⟩

def checkDen (big : Bool) (p : Shape R) (d : Tri R) : Tri R :=
  if big then Tri.product p (denom3 p) d
  else ⟨(p.c*(p.c+num 1))^4*d.i,num 0,num 0⟩

def fac (p : Shape R) (J : R) := num 12 * J * p.c^4

def amplitudes (p : Shape R) (J : R) (d : Tri R) (v : Row R) :=
  Tri.scale (fac p J) (Tri.product p (Tri.fourth p d) (Tri.cube p (weight3 p v)))

def residueTest (big : Bool) (p : Shape R) (J : R) (d : Tri R) (v : Row R) :=
  if big then obstruction (-v 0) (Tri.symm p (amplitudes p J d v))
  else (-v 0)^3 - fac p J * d.i^4 * weight v (-p.c)^3

end

variable {p : Shape K} {d : Tri K} {v M : Row K} {r s t u J : K} {big : Bool}

def denominator (p : Shape K) (r : K) :=
  (r*(r-1))^4 * (p.b + 2*p.a*r + 3*r^2)

def Power (p : Shape K) (J r u : K) := u^3 * denominator p r ^ 4 = fac p J

/-- 单根的实际幅已经吸收位置的负四次幂。 -/
def Amps (big : Bool) (p : Shape K) (J : K) (M : Row K) : Prop :=
  if big then
    ∃ r s t a b c : K, p = cubic r s t ∧ Power p J r a ∧ Power p J s b ∧ Power p J t c ∧
      ∀ i < 5, M i = r^i*a+s^i*b+t^i*c
  else
    ∃ a : K, a^3*((p.c*(p.c+1))^4)^4 = fac p J ∧ ∀ i < 5, M i = (-p.c)^i*a

def balance (v M : Row K) :=
  v 0+v 1*M 0+v 2*M 1+v 3*M 2+v 4*M 3+v 5*M 4

theorem At.shiftAdd (h : At p r) (a : K) (q : Tri K) :
    (Tri.shiftAdd p a q).atPoint r = a+r*q.atPoint r := by
  rw [← h.shift]
  simp only [Tri.shiftAdd,Tri.atPoint,add_assoc]

theorem At.weight (h : At p r) (v : Row K) : (weight3 p v).atPoint r = weight v r := by
  simp only [weight3,h.shiftAdd]
  rfl

theorem At.denom (h : At p r) : (denom3 p).atPoint r = denominator p r := by
  rw [denom3,h.product,h.fourth]
  simp only [Tri.atPoint,denominator,num,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  ring

theorem Power.read (ha : Power p J r u) (h : At p r)
    (hd : checkDen true p d = ⟨1,0,0⟩) (v : Row K) :
    (amplitudes p J d v).atPoint r = (weight v r*u)^3 := by
  have he := congrArg (fun q => Tri.atPoint q r) hd
  change (Tri.product p (denom3 p) d).atPoint r = _ at he
  rw [h.product,h.denom] at he
  have hh : denominator p r * d.atPoint r = 1 := by simpa [Tri.atPoint] using he
  unfold Power at ha
  rw [amplitudes,Tri.atPoint_scale,h.product,h.fourth,h.cube,h.weight,← ha]
  calc
    _ = (weight v r*u)^3 * (denominator p r * d.atPoint r)^4 := by ring
    _ = _ := by rw [hh,one_pow,mul_one]

theorem Amps.zero (ha : Amps big p J M) (hd : checkDen big p d = ⟨1,0,0⟩)
    (hv : balance v M = 0) : residueTest big p J d v = 0 := by
  cases big with
  | false =>
    obtain ⟨a,he,hm⟩ := (show ∃ a : K, a^3*((p.c*(p.c+1))^4)^4 = fac p J ∧
      ∀ i < 5, M i = (-p.c)^i*a from ha)
    have hh : (p.c*(p.c+1))^4*d.i = 1 := by simpa [checkDen,num] using congrArg Tri.i hd
    have hw : -v 0 = weight v (-p.c)*a := by
      rw [balance,hm 0 (by decide),hm 1 (by decide),hm 2 (by decide),
        hm 3 (by decide),hm 4 (by decide)] at hv
      unfold weight
      linear_combination -hv
    simp only [residueTest,Bool.false_eq_true,ite_false,hw,← he]
    linear_combination -weight v (-p.c)^3*a^3*(congrArg (· ^ (4:ℕ)) hh)
  | true =>
    simp only [Amps,ite_true] at ha
    obtain ⟨r,s,t,a,b,c,rfl,ha,hb,hc,hm⟩ := ha
    have hw : -v 0 = weight v r*a+weight v s*b+weight v t*c := by
      rw [balance,hm 0 (by decide),hm 1 (by decide),hm 2 (by decide),
        hm 3 (by decide),hm 4 (by decide)] at hv
      unfold weight
      linear_combination -hv
    have hr : At (cubic r s t) r := by simp only [At,cubic]; ring
    have hs : At (cubic r s t) s := by simp only [At,cubic]; ring
    have ht : At (cubic r s t) t := by simp only [At,cubic]; ring
    simp only [residueTest,ite_true,Tri.symm_eq,ha.read hr hd,hb.read hs hd,hc.read ht hd,hw]
    exact obstruction_zero _ _ _

end J2.Fourteen392.Place
