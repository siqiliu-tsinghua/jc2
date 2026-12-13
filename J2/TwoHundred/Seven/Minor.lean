module

public import J2.GD.Jet.Theta
public import J2.Good.Dilation

/-! # A four-row compatibility test over arbitrary coefficient rings -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.TwoHundred.Seven
open Good

section
variable {R : Type*} [CommRing R]

def minor (A B : ℕ → R) (i j : ℕ) := A i * B j - A j * B i

def det4 (A B D T : ℕ → R) :=
  minor A B 0 1 * minor D T 2 3 - minor A B 0 2 * minor D T 1 3 +
  minor A B 0 3 * minor D T 1 2 + minor A B 1 2 * minor D T 0 3 -
  minor A B 1 3 * minor D T 0 2 + minor A B 2 3 * minor D T 0 1

theorem det4_relation {A B D T : ℕ → R} {a b d t : R}
    (h : ∀ i < 4, a*A i = b*B i+d*D i+t*T i) : a*det4 A B D T = 0 := by
  have hm (i j : ℕ) (hi : i < 4) (hj : j < 4) :
      a*minor A B i j = d*minor D B i j+t*minor T B i j := by
    rw [minor,mul_sub,← mul_assoc,← mul_assoc,h i hi,h j hj]
    unfold minor
    ring
  unfold det4
  simp only [mul_add,mul_sub,← mul_assoc]
  rw [hm 0 1 (by decide) (by decide),hm 0 2 (by decide) (by decide),
    hm 0 3 (by decide) (by decide),hm 1 2 (by decide) (by decide),
    hm 1 3 (by decide) (by decide),hm 2 3 (by decide) (by decide)]
  unfold minor
  ring

def tangent (f : Polynomial R) (i : ℕ) := (i+1:R)*f.coeff (i+1)

def level (f : Polynomial R) (i : ℕ) := (6-i:R)*f.coeff i

def shift (f : Polynomial R) : ℕ → R
  | 1 => 3*f.coeff 1
  | 2 => 2*(f.coeff 1)^2
  | 3 => -9*f.coeff 3+8*f.coeff 1*f.coeff 2-2*(f.coeff 1)^3
  | _ => 0

def euler (m : ℕ) (f H : Polynomial R) :=
  (m:Polynomial R)*(X*derivative f*H)-3*(f*(X*derivative H))

def tail (f H : Polynomial R) (i : ℕ) := (euler 5 f H).coeff (i+12)

def delta (f H : Polynomial R) := det4 (tangent f) (level f) (shift f) (tail f H)

end

variable {K : Type*} [Field K]

theorem euler_eq (m : ℕ) (f H : Polynomial K) : euler m f H = GD.theta m 3 f H := by
  simp only [euler,GD.theta,GD.radial,Nat.cast_ofNat]

section
variable {R S : Type*} [CommRing R] [CommRing S]

theorem euler_map (m : ℕ) (f H : Polynomial R) (φ : R →+* S) :
    euler m (f.map φ) (H.map φ) = (euler m f H).map φ := by
  simp only [euler,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_natCast,
    Polynomial.map_ofNat,map_X,derivative_map]

theorem delta_map (f H : Polynomial R) (φ : R →+* S) :
    delta (f.map φ) (H.map φ) = φ (delta f H) := by
  simp only [delta,det4,minor,tangent,level,shift,tail,euler_map,coeff_map,
    map_add,map_sub,map_mul,map_ofNat,map_neg,map_pow,map_natCast,map_one,map_zero]

end

theorem euler_dilate (m : ℕ) (f H : Polynomial K) (a : K) :
    euler m (dilate a f) (dilate a H) = dilate a (euler m f H) := by
  simp only [euler,map_sub,map_mul,map_natCast,map_ofNat,dilate_X,derivative_dilate]
  ring

theorem det4_weight (A B D T : ℕ → K) (a : K) :
    det4 (fun i => A i*a^(i+1)) (fun i => B i*a^i)
        (fun i => D i*a^i) (fun i => T i*a^(i+12)) = det4 A B D T*a^19 := by
  unfold det4 minor
  ring

theorem delta_dilate (f H : Polynomial K) (a : K) :
    delta (dilate a f) (dilate a H) = delta f H*a^19 := by
  have hs : shift (dilate a f) = fun i => shift f i*a^i := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | i+4 => simp only [shift,coeff_dilate]; ring
  unfold delta
  rw [hs,← det4_weight]
  unfold tangent level tail
  simp only [euler_dilate,coeff_dilate,mul_assoc]

end J2.TwoHundred.Seven
