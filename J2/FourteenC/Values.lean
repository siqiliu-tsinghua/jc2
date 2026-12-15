module

public import J2.FourteenC.Table

/-! # The fourth root and all four responses on the cubic family -/

@[expose] public section
noncomputable section
namespace J2.FourteenC
open Polynomial Fourteen

variable {R : Type*} [CommRing R] {w f g : R[X]} {a b c d e t z : R}

open Check.Filtered

def point (z a t b d e c : R) : Point R :=
  ⟨z,fun i => if i = 2 then a else if i = 3 then t else if i = 5 then b else
    if i = 7 then d else if i = 11 then e else c⟩

theorem mean_run (z a t b d e c : R) :
    Form.run (point z a t b d e c) mean = C (a) := by
  simp [mean,Check.Filtered.factor,point,Check.value_prime _ (by decide : Nat.Prime 2)]

theorem tau_run (z a t b d e c : R) :
    Form.run (point z a t b d e c) tau = C (t) := by
  simp [tau,Check.Filtered.factor,point,Check.value_prime _ (by decide : Nat.Prime 3)]

theorem first_run (z a t b d e c : R) :
    Form.run (point z a t b d e c) first = C (z^70*b) := by
  simp [first,Check.Filtered.factor,point,Check.value_prime _ (by decide : Nat.Prime 5)]

theorem second_run (z a t b d e c : R) :
    Form.run (point z a t b d e c) second = C (z^70*d) := by
  simp [second,Check.Filtered.factor,point,Check.value_prime _ (by decide : Nat.Prime 7)]

theorem middle_run (z a t b d e c : R) :
    Form.run (point z a t b d e c) middle = C (z^70*e) := by
  simp [middle,Check.Filtered.factor,point,Check.value_prime _ (by decide : Nat.Prime 11)]

theorem bottom_run (z a t b d e c : R) :
    Form.run (point z a t b d e c) bottom = C (z^105*c) := by
  simp [bottom,Check.Filtered.factor,point,Check.value_prime _ (by decide : Nat.Prime 13)]

def model (a t b d e c : R) : R[X] :=
  ((1+C a*X)^3+C e*X^2*(1+C a*X)+C c*X^3)*(1+C b*X+C d*X^2)*(1+C t*X^5)

theorem input_run (z a t b d e c : R) : Form.run (point z a t b d e c) input =
    model a t (z^70*b) (z^70*d) (z^70*e) (z^105*c) := by
  simp only [input,model,Form.run_mono,Form.run_add,Form.run_mul,Form.run_num,Form.run_power,mean_run,tau_run,
    first_run,second_run,middle_run,bottom_run,Nat.cast_one,pow_one]

def weight (a t : R) := a^5*(t^3+2*a^5*t^2+3*a^10*t+4*a^15)

def mult := mean.power 5*(tau.power 3+Form.num 2*mean.power 5*tau.power 2+
    Form.num 3*mean.power 10*tau+Form.num 4*mean.power 15)

theorem run_mult : Form.run (point z a t b d e c) mult = C (weight a t) := by
  simp only [mult,weight,Form.run_mul,Form.run_add,Form.run_num,Form.run_power,mean_run,tau_run,
    map_mul,map_pow,map_ofNat,map_add,Nat.cast_ofNat]

structure Values (w : R[X]) (a t b d e c : R) : Prop where
  k1 : w.coeff 1 = 2*a+4*b
  k2 : w.coeff 2 = a^2+4*d+3*a*b+4*e
  k3 : w.coeff 3 = 4*a^2*b+3*a*d+4*c
  k4 : w.coeff 4 = 4*a^2*d+a*c
  r2 : response w 2 = 2*weight a t*b
  r3 : response w 3 = weight a t*(2*a*b+4*d)
  r4 : response w 4 = 4*a*weight a t*d
  r5 : response w 5 = 0

variable [CharP R 5]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem values (hz : z^121 = 0) (hs : Stem f g w)
    (he : f = model a t (z^70*b) (z^70*d) (z^70*e) (z^105*c)) :
    Values w a t (z^70*b) (z^70*d) (z^70*e) (z^105*c) := by
  let q := point z a t b d e c
  have ht := Sheet.fits5 (q:=q) (d:=121) hz ((input_run ..).trans he.symm) hs verified
  have get {l r : Form} (h : Form.check 5 121 0 (l-r) = true) :
      Form.run (point z a t b d e c) l = Form.run (point z a t b d e c) r := by
    have hh := Form.eq_zero (e:=q) (by decide) (by decide) hz h
    rw [Form.run_sub,sub_eq_zero] at hh
    exact hh
  have h0 := get (l:=table.k 1)
    (r:=Form.num 2*mean+Form.num 4*first) (by decide +kernel)
  have h1 := get (l:=table.k 2)
    (r:=mean.power 2+Form.num 4*second+Form.num 3*mean*first+Form.num 4*middle) (by decide +kernel)
  have h2 := get (l:=table.k 3)
    (r:=Form.num 4*mean.power 2*first+Form.num 3*mean*second+Form.num 4*bottom) (by decide +kernel)
  have h3 := get (l:=table.k 4)
    (r:=Form.num 4*mean.power 2*second+mean*bottom) (by decide +kernel)
  have h4 := get (l:=table.r 2)
    (r:=Form.num 2*mult*first) (by decide +kernel)
  have h5 := get (l:=table.r 3)
    (r:=mult*(Form.num 2*mean*first+Form.num 4*second)) (by decide +kernel)
  have h6 := get (l:=table.r 4)
    (r:=Form.num 4*mean*mult*second) (by decide +kernel)
  have h7 := get (l:=table.r 5)
    (r:=Form.num 0) (by decide +kernel)
  dsimp only [q] at ht
  simp only [Form.run_add,Form.run_mul,Form.run_num,Form.run_power,mean_run,
    first_run,second_run,middle_run,bottom_run,run_mult,map_mul,map_pow,
    ht.k (by decide : 1 ≤ 5),
    ht.k (by decide : 2 ≤ 5),
    ht.k (by decide : 3 ≤ 5),
    ht.k (by decide : 4 ≤ 5),
    ht.r (by decide : 2 ≤ 5),
    ht.r (by decide : 3 ≤ 5),
    ht.r (by decide : 4 ≤ 5),
    ht.r (by decide : 5 ≤ 5),Nat.cast_ofNat,Nat.cast_zero] at h0 h1 h2 h3 h4 h5 h6 h7
  constructor <;> apply C_injective <;>
    simp only [map_add,map_pow,map_mul,map_ofNat,map_zero] <;> assumption

end J2.FourteenC
