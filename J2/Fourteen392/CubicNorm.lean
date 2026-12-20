module

public import J2.Fourteen392.Eliminate

/-! # 由三个实际立方幅得到最后一行的必要方程 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392.Place
open Polynomial Orbit360 Check.Horner Check.Packed Check.Lanes.Quotient


variable {K R : Type*} [Field K] {x : K} {c : Plan}

/-- 一个至多二次的多项式，或三个初等对称式。 -/
structure Tri (R : Type*) where
  i : R
  j : R
  k : R

def Tri.atPoint [Add R] [Mul R] (q : Tri R) (r : R) := q.i + r*(q.j + r*q.k)

def elementary [Add R] [Mul R] (r s t : R) : Tri R :=
  ⟨r+s+t, r*s+r*t+s*t,r*s*t⟩

def cubic (r s t : K) : Shape K := ⟨-(r*s*t),r*s+r*t+s*t,-(r+s+t),1⟩

variable {r s t a b d : K}

section
variable [Add R] [Sub R] [Neg R] [Mul R] [NatCast R] [Pow R ℕ]

def Tri.shift (p : Shape R) (q : Tri R) : Tri R :=
  ⟨-(p.c*q.k),q.i-p.b*q.k,q.j-p.a*q.k⟩

def Tri.scale (a : R) (q : Tri R) : Tri R := ⟨a*q.i,a*q.j,a*q.k⟩

def Tri.product (p : Shape R) (q v : Tri R) : Tri R :=
  let w := shift p v
  let y := shift p w
  ⟨q.i*v.i + q.j*w.i + q.k*y.i, q.i*v.j + q.j*w.j + q.k*y.j,
    q.i*v.k + q.j*w.k + q.k*y.k⟩

def Tri.cube (p : Shape R) (q : Tri R) := product p q (product p q q)

def Tri.fourth (p : Shape R) (q : Tri R) :=
  let r := product p q q
  product p r r

def Tri.symm (p : Shape R) (q : Tri R) : Tri R :=
  let v := shift p q
  let w := shift p v
  ⟨q.i+v.j+w.k,
    q.i*v.j + q.i*w.k + v.j*w.k - q.j*v.i - q.k*w.i - v.k*w.j,
    q.i*(v.j*w.k-v.k*w.j) + q.j*(w.i*v.k-v.i*w.k) + q.k*(v.i*w.j-v.j*w.i)⟩

/-- 设三个量的和为 m，它们的立方的初等对称式为 q。消掉原来的
第二对称式，再对原积满足的三次式取范数。 -/
def obstruction (m : R) (q : Tri R) : R :=
  let y := m^3
  let u := y-q.i
  let A := u^3 + num 27*q.k - num 27*y*q.j
  let B := num 9*u^2 - num 27*y*u
  let C := num 27*u
  A^3 + B^3*q.k + C^3*q.k^2 - num 3*A*B*C*q.k

end

def At (p : Shape K) (r : K) := p.c + p.b*r + p.a*r^2 + r^3 = 0
variable {p : Shape K} {q v : Tri K}

theorem At.shift (h : At p r) (q : Tri K) :
    (Tri.shift p q).atPoint r = r*q.atPoint r := by
  unfold At at h
  simp only [Tri.atPoint,Tri.shift]
  linear_combination -q.k*h

theorem At.product (h : At p r) (q v : Tri K) :
    (Tri.product p q v).atPoint r = q.atPoint r * v.atPoint r := by
  have he : (Tri.product p q v).atPoint r = q.i*v.atPoint r +
      q.j*(Tri.shift p v).atPoint r + q.k*(Tri.shift p (Tri.shift p v)).atPoint r := by
    simp only [Tri.product,Tri.atPoint]
    ring
  simp only [he,h.shift]
  simp only [Tri.atPoint]
  ring

theorem At.cube (h : At p r) (q : Tri K) :
    (Tri.cube p q).atPoint r = q.atPoint r ^ 3 := by
  rw [Tri.cube,h.product,h.product]; ring

theorem At.fourth (h : At p r) (q : Tri K) :
    (Tri.fourth p q).atPoint r = q.atPoint r ^ 4 := by
  simp only [Tri.fourth,h.product]
  ring

theorem Tri.atPoint_scale (v : Tri K) (r d : K) :
    (Tri.scale d v).atPoint r = d*v.atPoint r := by
  simp only [Tri.scale,Tri.atPoint]
  ring

set_option maxHeartbeats 1200000 in
theorem Tri.symm_eq (q : Tri K) (r s t : K) :
    symm (cubic r s t) q = elementary (q.atPoint r) (q.atPoint s) (q.atPoint t) := by
  simp only [symm,shift,atPoint,cubic,elementary,Tri.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

theorem obstruction_aux (m y z : K) :
    obstruction m ⟨m^3-3*m*y+3*z,y^3-3*y*m*z+3*z^2,z^3⟩ = 0 := by
  let q : Tri K := ⟨m^3-3*m*y+3*z,y^3-3*y*m*z+3*z^2,z^3⟩
  let u := m^3-q.i
  let A := u^3 + 27*q.k - 27*m^3*q.j
  let B := 9*u^2 - 27*m^3*u
  let C := 27*u
  have he : A + B*z + C*z^2 = 0 := by
    dsimp [A,B,C,u,q]
    ring
  change obstruction m q = 0
  rw [obstruction]
  simp only [num,Nat.cast_ofNat]
  change A^3+B^3*z^3+C^3*(z^3)^2-3*A*B*C*z^3 = 0
  linear_combination (A^2+(B*z)^2+(C*z^2)^2-A*(B*z)-A*(C*z^2)-(B*z)*(C*z^2))*he

theorem obstruction_zero (r s t : K) :
    obstruction (r+s+t) (elementary (r^3) (s^3) (t^3)) = 0 := by
  convert obstruction_aux (r+s+t) (r*s+r*t+s*t) (r*s*t) using 2
  simp only [elementary,Tri.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

end J2.Fourteen392.Place
