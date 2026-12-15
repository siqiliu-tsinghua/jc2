module

public import J2.FourteenA.Table
public import J2.FourteenA.Model

/-! # Reading the first family's linear system at precision twenty -/

@[expose] public section
noncomputable section
namespace J2.FourteenA
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {R S : Type*} [CommRing R] [CommRing S] {f g w U V : R[X]} {a b c d : R} {i j n : ℕ}

open Check.Filtered
variable {u v : R}

def point (a u v : R) : Point R := ⟨a,fun i => if i = 2 then u else v⟩

theorem scale_run (a u v : R) : Form.run (point a u v) scale = C a := by
  simp [scale,Check.Filtered.factor,point,Check.value_one]

theorem middle_run (a u v : R) : Form.run (point a u v) middle = C u := by
  simp [middle,Check.Filtered.factor,point,Check.value_prime _ (by decide : Nat.Prime 2)]

theorem bottom_run (a u v : R) : Form.run (point a u v) bottom = C v := by
  simp [bottom,Check.Filtered.factor,point,Check.value_prime _ (by decide : Nat.Prime 3)]

theorem ten_run (a u v : R) : Form.run (point a u v) ten = (1+C a*X)*model a u v := by
  simp only [ten,Form.run_add,Form.run_mul,Form.run_num,Form.run_mono,Form.run_power,scale_run,
    middle_run,bottom_run,model,map_mul,map_pow,map_ofNat,Nat.cast_ofNat,Nat.cast_one,pow_one]

structure Values (w : R[X]) (a u v : R) : Prop where
  k₁ : w.coeff 1 = 9*a
  k₂ : w.coeff 2 = 11*a^2
  k₄ : w.coeff 4 = a^4
  a1 : a₁ w = 18*a^2
  a0 : a₀ w = 7*a^3
  a2 : a₂ w = 15*u
  b1 : b₁ w = 0
  b0 : b₀ w = 10*a^2*v*(v+u^2)
  b2 : b₂ w = 15*a^4*v*(v+u^2)
  off : response w 4 = 0

variable [CharP R 25]

theorem read_at {l r s : Form} (ha : a^20 = 0) (hb : 5*a^5 = 0)
    (he : Form.check 25 20 0 (l-r-Form.num 5*scale.power 5*s) = true) :
    Form.run (point a u v) l = Form.run (point a u v) r := by
  have hh := Form.eq_zero (e := point a u v) (by decide) (by decide) ha he
  rw [Form.run_sub,Form.run_sub,Form.run_mul,Form.run_mul,Form.run_num,
    Form.run_power,scale_run,← map_pow,← map_natCast C,← map_mul,Nat.cast_ofNat,hb,
    map_zero,zero_mul,sub_zero,sub_eq_zero] at hh
  exact hh

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 6000 in
theorem values (ha : a^20 = 0) (hb : 5*a^5 = 0)
    (hs : Sheet.Fits (point a u v) w table) : Values w a u v := by
  have h0 := read_at (u := u) (v := v) ha hb
    (l := table.k 1)
    (r := Form.num 9*scale)
    (s := Form.num 0) (by decide +kernel)
  have h1 := read_at (u := u) (v := v) ha hb
    (l := table.k 2)
    (r := Form.num 11*scale.power 2)
    (s := Form.num 0) (by decide +kernel)
  have h2 := read_at (u := u) (v := v) ha hb
    (l := table.k 4)
    (r := scale.power 4)
    (s := Form.num 0) (by decide +kernel)
  have h3 := read_at (u := u) (v := v) ha hb
    (l := Form.num 7*(-(Form.num 81)*table.k 2+Form.num 65*(table.k 1).power 2))
    (r := Form.num 18*scale.power 2)
    (s := Form.num 0) (by decide +kernel)
  have h4 := read_at (u := u) (v := v) ha hb
    (l := Form.num 7*(Form.num 99*table.k 3+Form.num 65*table.k 1*table.k 2))
    (r := Form.num 7*scale.power 3)
    (s := Form.num 0) (by decide +kernel)
  have h5 := read_at (u := u) (v := v) ha hb
    (l := Form.num 7*(Form.num 1305*table.k 5-Form.num 65*table.k 1*table.k 4))
    (r := Form.num 15*middle)
    (s := Form.num 2) (by decide +kernel)
  have h6 := read_at (u := u) (v := v) ha hb
    (l := Form.num 114*table.r 2+Form.num 1520*table.k 1*table.c 20)
    (r := Form.num 0)
    (s := Form.num 3*scale*(middle*bottom+middle.power 3)+
      Form.num 4*scale.power 6*(bottom+middle.power 2)) (by decide +kernel)
  have h7 := read_at (u := u) (v := v) ha hb
    (l := Form.num 228*table.r 3+Form.num 1520*table.k 2*table.c 20)
    (r := Form.num 10*scale.power 2*bottom*(bottom+middle.power 2))
    (s := Form.num 3*scale.power 2*(middle*bottom+middle.power 3)+
      Form.num 2*scale.power 7*(bottom+middle.power 2)) (by decide +kernel)
  have h8 := read_at (u := u) (v := v) ha hb
    (l := Form.num 228*table.r 5-Form.num 1520*table.k 4*table.c 20)
    (r := Form.num 15*scale.power 4*bottom*(bottom+middle.power 2))
    (s := scale.power 4*(middle*bottom+middle.power 3)) (by decide +kernel)
  have h9 := read_at (u := u) (v := v) ha hb
    (l := table.r 4)
    (r := Form.num 0)
    (s := scale.power 3*(middle*bottom+middle.power 3)+
      Form.num 3*scale.power 8*(bottom+middle.power 2)) (by decide +kernel)
  simp only [Form.run_add,Form.run_sub,Form.run_neg,Form.run_mul,Form.run_power,
    Form.run_num,scale_run,middle_run,bottom_run,
    hs.k (by decide : 1 ≤ 5),hs.k (by decide : 2 ≤ 5),hs.k (by decide : 3 ≤ 5),
    hs.k (by decide : 4 ≤ 5),hs.k (by decide : 5 ≤ 5),hs.c (by decide : 20 ≤ 24),
    hs.r (by decide : 2 ≤ 5),hs.r (by decide : 3 ≤ 5),hs.r (by decide : 4 ≤ 5),
    hs.r (by decide : 5 ≤ 5),Nat.cast_ofNat,Nat.cast_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  constructor <;> apply C_injective <;>
    simp only [a₁,a₀,a₂,b₁,b₀,b₂,map_neg,map_add,map_mul,map_ofNat,map_sub,map_pow,map_zero] <;>
    assumption

end J2.FourteenA
