module

public import J2.ThreeEightyNine.Jet.Data

/-! # Homogeneous equations before choosing coordinates -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Jet
open Polynomial Eightfold.Mother

section
variable {R : Type*} [CommRing R]

/-- The three independent coordinates are the Lagrange weights, not the
values of the interpolated polynomial. -/
def sqVal (a b c x : R) := (a-b)*(a-c)*x^2
def cubVal (a b c x : R) (L : R[X]) := L.eval a*((a-b)*(a-c)*x)^3
def alt (A B : R) := (B-A)*(7*B^2+13*A*B+7*A^2)
def tang (a b c x y z : R) := ((a-b)+(a-c))*x+(a-c)*y+(a-b)*z
def eqSlope (a b c x y z u : R) (L : R[X]) :=
  5*L.eval a*(tang a b c x y z+u)+
    (4*((a-b)+(a-c))*L.eval a+3*((a-b)*(a-c))*(derivative L).eval a)*x

@[mk_iff packet_iff]
structure Packet (a b c x y z u v w : R) (L : R[X]) : Prop where
  pair : sqVal b c a y = sqVal a b c x
  choices : alt (sqVal a b c x) (sqVal c a b z) = 0
  left : cubVal b c a y L = cubVal a b c x L
  right : cubVal c a b z L = cubVal a b c x L
  atA : eqSlope a b c x y z u L = 0
  atB : eqSlope b c a y z x v L = 0
  atC : eqSlope c a b z x y w L = 0
  uv : u*v = -(x+y+z)*((b-c)*u+(a-c)*v)
  uw : u*w = -(x+y+z)*((c-b)*u+(a-b)*w)
  vw : v*w = -(x+y+z)*((c-a)*v+(b-a)*w)

variable {S : Type*} [CommRing S]

theorem packet_map (i : R →+* S) (a b c x y z u v w : R) (L : R[X]) :
    Packet (i a) (i b) (i c) (i x) (i y) (i z) (i u) (i v) (i w) (L.map i) ↔
    i (sqVal b c a y) = i (sqVal a b c x) ∧
    i (alt (sqVal a b c x) (sqVal c a b z)) = 0 ∧
    i (cubVal b c a y L) = i (cubVal a b c x L) ∧
    i (cubVal c a b z L) = i (cubVal a b c x L) ∧
    i (eqSlope a b c x y z u L) = 0 ∧
    i (eqSlope b c a y z x v L) = 0 ∧
    i (eqSlope c a b z x y w L) = 0 ∧
    i (u*v) = i (-(x+y+z)*((b-c)*u+(a-c)*v)) ∧
    i (u*w) = i (-(x+y+z)*((c-b)*u+(a-b)*w)) ∧
    i (v*w) = i (-(x+y+z)*((c-a)*v+(b-a)*w)) := by
  simp only [packet_iff,sqVal,alt,cubVal,eqSlope,tang,map_mul,map_add,map_sub,map_pow,
    map_ofNat,map_neg,derivative_map,eval_map_apply]

theorem Packet.map (i : R →+* S) {a b c x y z u v w : R} {L : R[X]}
    (h : Packet a b c x y z u v w L) :
    Packet (i a) (i b) (i c) (i x) (i y) (i z) (i u) (i v) (i w) (L.map i) := by
  rw [packet_map,h.pair,h.choices,h.left,h.right,h.atA,h.atB,h.atC,h.uv,h.uw,h.vw,map_zero]
  simp

theorem packet_of_map {i : R →+* S} (hi : Function.Injective i) {a b c x y z u v w : R}
    {L : R[X]} (h : Packet (i a) (i b) (i c) (i x) (i y) (i z) (i u) (i v) (i w) (L.map i)) :
    Packet a b c x y z u v w L := by
  rw [packet_map] at h
  simpa only [← map_zero i,hi.eq_iff,packet_iff] using h
end

end J2.ThreeEightyNine.Jet
