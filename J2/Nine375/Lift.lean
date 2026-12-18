module

public import J2.Nine375.Quint
public import J2.Nine375.SourceRow
public import J2.Residue.Linear
public import J2.Residue.ReadZoom

/-! # Combining the third, fourth and fifth tests at a single index -/

@[expose] public section
noncomputable section
namespace J2.Nine375
open Polynomial Residue Poles
open scoped Classical

open Cluster
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V W G : Plane K} {z a b v J : K} {f L : K[X]} {i p w N : ℕ}

def top (P Q : Plane K) (u v : K) :=
  y K^2*Q*(Q^4-P^5-MvPolynomial.C u*(x K^15*(P^1*Q^3))-
    MvPolynomial.C v*(x K^30*(P^2*Q^2)))

omit [CharZero K] [IsAlgClosed K] in
theorem parent (h : Tests P Q) (a b u v : K) :
    Value (P^5) (top (MvPolynomial.C a*P) (MvPolynomial.C b*Q) u v) 180 800 79 0 := by
  have h₅ := (h.fifth.pad (b^5) 0).remove (MvPolynomial.C (a^5*b)*y K^2*Q)
  have h₄ := (h.fourth.enlarge h.first (by decide) (by decide)).pad (-(u*a*b^4)) 15
  have h₃ := (h.cube.enlarge h.pair (by decide) (by decide)).pad (-(v*a^2*b^3)) 30
  rw [show P^4*P = P^5 by ring] at h₄
  rw [show P^3*P^2 = P^5 by ring] at h₃
  have ht := (h₅.add h₄).add h₃
  simp only [mul_zero,add_zero] at ht
  convert ht using 1
  unfold top
  simp only [map_mul,map_pow,map_neg]
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem zoom_top (hp : zoom 13 8 P = x K^468*U) (hq : zoom 13 8 Q = x K^585*V)
    (u v : K) :
    zoom 13 8 (top P Q u v) = x K^2951*(y K^2*V*delta U V u v) := by
  have hx : zoom 13 8 (x K) = x K^8 := subst_x _ _
  have hy : zoom 13 8 (y K) = x K^13*y K := subst_y _ _
  have hc (c : K) : zoom 13 8 (MvPolynomial.C c) = MvPolynomial.C c := subst_C _ _ _
  simp only [top,delta,map_mul,map_sub,map_pow,hp,hq,hx,hy,hc]
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem lifted (t : Tie P Q 4 5 9 13 8) (h : Tests P Q) (ha : a ≠ 0) (b u v : K) :
    let U := MvPolynomial.C a*focus 13 8 (4*9) P
    let V := MvPolynomial.C b*focus 13 8 (5*9) Q
    AtIndex (U^5) (y K^2*V*delta U V u v) 180 128 8 0 := by
  have hc (c : K) : zoom 13 8 (MvPolynomial.C c) = MvPolynomial.C c := subst_C _ _ _
  have hp : zoom 13 8 (MvPolynomial.C a*P) =
      x K^468*(MvPolynomial.C a*focus 13 8 (4*9) P) := by
    have hh := t.first
    rw [← Nat.cast_mul] at hh
    rw [map_mul,hc,zoom_eq hh,mul_left_comm]
    rfl
  have hq : zoom 13 8 (MvPolynomial.C b*Q) =
      x K^585*(MvPolynomial.C b*focus 13 8 (5*9) Q) := by
    have hh := t.second
    rw [← Nat.cast_mul] at hh
    rw [map_mul,hc,zoom_eq hh,mul_left_comm]
    rfl
  have ht := (parent h a b u v).zoom_to (M := 128) (j := 8) (by decide) t.ap t.bp
    (t.first.inward_power 5) (zoom_top hp hq u v) rfl (by decide)
  rw [show focus 13 8 180 (P^5) = _ from t.first.focus_power 5] at ht
  dsimp only
  rw [mul_pow,← map_pow]
  simpa only [map_one,one_mul] using ht.scale_zero (pow_ne_zero 5 ha) 1

end J2.Nine375
