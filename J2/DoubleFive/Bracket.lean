module

public import J2.DoubleFive.Coordinate

/-! # Bracket formula in powers of the common quadratic -/

@[expose] public section
noncomputable section
namespace J2.DoubleFive
open MvPolynomial

variable {K : Type*} [Field K] (a b d : K)

def atom (i t p : ℕ) := x K^i*y K^t*quad a b d^p

def dx := -(C a*x K+2*C b*x K^2)*y K+3*C d*x K^3

def dy := 2*y K-(1+C a*x K+C b*x K^2)

theorem quad_dx : x K*pderiv 0 (quad a b d) = dx a b d := by
  simp [quad,dx,x,y]
  ring

theorem quad_dy : pderiv 1 (quad a b d) = dy a b := by
  simp [quad,dy,x,y]

private theorem radial_x (i : ℕ) : radial i (x K^i) = 0 := by
  have h := radial_pow 1 (x K) i
  rw [mul_one,show radial 1 (x K) = 0 by simp [radial,x],mul_zero] at h
  exact h

theorem atom_radial (r : ℤ) (i t p : ℕ) :
    radial r (atom a b d i t p) =
      C ((r:K)-i)*atom a b d i t p -
        C (p:K)*atom a b d i t (p-1)*dx a b d := by
  have hx := radial_mul i (r-i) (x K^i) (y K^t*quad a b d^p)
  rw [add_sub_cancel,radial_x,zero_mul,zero_add] at hx
  rw [atom,mul_assoc,hx,radial,pderiv_mul,pderiv_pow,pderiv_pow,
    show pderiv 0 (y K) = 0 by simp [y],← quad_dx]
  simp only [atom,map_sub,map_intCast,map_natCast,Int.cast_sub,Int.cast_natCast]
  ring

theorem atom_dy (i t p : ℕ) :
    pderiv 1 (atom a b d i t p) =
      C (t:K)*atom a b d i (t-1) p +
        C (p:K)*atom a b d i t (p-1)*dy a b := by
  simp only [atom,pderiv_mul,pderiv_pow,show pderiv 1 (x K) = 0 by simp [x],
    show pderiv 1 (y K) = 1 by simp [y],quad_dy,map_natCast]
  ring

def half (r : ℤ) (i t p l k m : ℕ) :=
  C (((r:K)-i)*k)*atom a b d (i+l) (t+(k-1)) (p+m) +
    C (((r:K)-i)*m)*atom a b d (i+l) (t+k) (p+(m-1))*dy a b +
    C ((t:K)*m)*atom a b d (i+l) (t-1+k) (p+(m-1))*dx a b d

theorem bracket_atom (r s : ℤ) (i t p l k m : ℕ) :
    localJac r s (atom a b d i t p) (atom a b d l k m) =
      half a b d r i t p l k m - half a b d s l k m i t p := by
  rw [localJac,atom_radial,atom_radial,atom_dy,atom_dy]
  simp only [half,atom,pow_add,map_mul]
  ring

def axisY (u v t i p : ℕ) :=
  2*coord a b d u v (t+1) i p - coord a b d u v t i p -
    a*coord a b d u v t (i+1) p - b*coord a b d u v t (i+2) p

def axisX (u v t i p : ℕ) :=
  -(a*coord a b d u v (t+1) (i+1) p + 2*b*coord a b d u v (t+1) (i+2) p) +
    3*d*coord a b d u v t (i+3) p

theorem read_dy (u v t i p : ℕ) :
    row a b d u v (atom a b d i t p*dy a b) = axisY a b d u v t i p := by
  have he : atom a b d i t p*dy a b =
      C 2*atom a b d i (t+1) p-atom a b d i t p-
        C a*atom a b d (i+1) t p-C b*atom a b d (i+2) t p := by
    simp only [atom,dy,map_ofNat,pow_add]
    ring
  rw [he,map_sub,map_sub,map_sub,row_scale,row_scale,row_scale]
  simp only [axisY,atom,row_read]

theorem read_dx (u v t i p : ℕ) :
    row a b d u v (atom a b d i t p*dx a b d) = axisX a b d u v t i p := by
  have he : atom a b d i t p*dx a b d =
      -(C a*atom a b d (i+1) (t+1) p+C (2*b)*atom a b d (i+2) (t+1) p)+
        C (3*d)*atom a b d (i+3) t p := by
    simp only [atom,dx,map_mul,map_ofNat,pow_add]
    ring
  rw [he,map_add,map_neg,map_add,row_scale,row_scale,row_scale]
  simp only [axisX,atom,row_read]

end J2.DoubleFive
