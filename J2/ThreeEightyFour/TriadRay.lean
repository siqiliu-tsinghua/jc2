module

public import J2.ThreeEightyFour.TriadAligned

/-! # Directional derivatives at finite points -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Triad
open Polynomial GD Poles Residue LightJet

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S U V T : Plane K} {A B f g : K[X]} {i j k n m : ℕ} {z w J a b c d u v : K}

open MvPolynomial (pderiv)

structure Ray (K : Type*) where
  s : K
  t : K
  dx : K
  dy : K

namespace Ray
omit [CharZero K] [IsAlgClosed K]

def atPair (s t : K) : Plane K →+* K :=
  (evalRingHom t).comp (border.toRingHom.comp (translateX s).toRingHom)

@[simp] theorem at_C (s t c : K) : atPair s t (MvPolynomial.C c) = c := by
  simp [atPair,translateX]

@[simp] theorem at_along (s t : K) (g : K[X]) : atPair s t (along g) = g.eval s := by
  simp [atPair,translateX_along,border_along,eval_comp]

@[simp] theorem at_y (s t : K) : atPair s t (y K) = t := by
  simp [atPair,translateX]

theorem at_coeff (s : K) (P : Plane K) (i : ℕ) :
    (border (translateX s P)).coeff i = (slice P i).eval s := by
  rw [border_coeff,show (translateX s P).coeff (idx 0 i) =
    (slice (translateX s P) i).coeff 0 from (slice_coeff _ _ _).symm,
    slice_translateX,coeff_zero_eq_eval_zero,eval_comp]
  simp

theorem regular (h : Keller P Q) (s t : K)
    (hx : atPair s t (pderiv 0 P) = 0) (hy : atPair s t (pderiv 1 P) = 0) : False := by
  obtain ⟨c,hc,he⟩ := h
  apply hc
  rw [← at_C s t c,← he,jac,map_sub,map_mul,map_mul,hx,hy,zero_mul,zero_mul,sub_zero]

def delta (r : Ray K) (P : Plane K) := r.dx*atPair r.s r.t (pderiv 0 P) +
  r.dy*atPair r.s r.t (pderiv 1 P)

def Rate (r : Ray K) (P : Plane K) (a : K) := r.delta P = a*atPair r.s r.t P

variable {r : Ray K}

theorem delta_mul (r : Ray K) (P Q : Plane K) :
    r.delta (P*Q) = r.delta P * atPair r.s r.t Q + atPair r.s r.t P * r.delta Q := by
  simp only [delta,MvPolynomial.pderiv_mul,map_add,map_mul]
  ring

theorem Rate.add (h : r.Rate P a) (k : r.Rate Q a) : r.Rate (P+Q) a := by
  unfold Rate delta at *
  rw [map_add,map_add,map_add,map_add,map_add]
  linear_combination h+k

theorem Rate.sub (h : r.Rate P a) (k : r.Rate Q a) : r.Rate (P-Q) a := by
  unfold Rate delta at *
  rw [map_sub,map_sub,map_sub,map_sub,map_sub]
  linear_combination h-k

theorem Rate.mul (h : r.Rate P a) (k : r.Rate Q b) : r.Rate (P*Q) (a+b) := by
  unfold Rate at *
  rw [delta_mul,map_mul,h,k]
  ring

theorem Rate.pow (h : r.Rate P a) (n : ℕ) : r.Rate (P^n) (n*a) := by
  induction n with
  | zero => simp [Rate,delta]
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul h

theorem scalar (r : Ray K) (c : K) : r.Rate (MvPolynomial.C c) 0 := by
  simp [Rate,delta]

theorem Rate.C_mul (h : r.Rate P a) (c : K) : r.Rate (MvPolynomial.C c*P) a := by
  simpa using (r.scalar c).mul h

theorem vanish (r : Ray K) (h : atPair r.s r.t P = 0) (k : atPair r.s r.t Q = 0) (a : K) :
    r.Rate (P*Q) a := by simp [Rate,delta_mul,h,k]

theorem horizontal (r : Ray K) (g : K[X]) :
    r.delta (along g) = r.dx*(derivative g).eval r.s := by
  simp [delta,along_dx,along_dy]

end Ray

theorem Rows.vertical (h : Rows P b c f) (hd : (base b).eval a ≠ 0) :
    ∃ t, Ray.atPair a t (pderiv 1 P) = 0 := by
  apply IsAlgClosed.exists_root (border (translateX a (pderiv 1 P)))
  have hn : (border (translateX a (pderiv 1 P))).coeff 47 ≠ 0 := by
    rw [Ray.at_coeff,slice_dy,h.top,eval_mul,eval_add,eval_natCast,eval_one,
      eval_mul,eval_C,eval_pow]
    exact mul_ne_zero (by norm_num) (mul_ne_zero h.cn (pow_ne_zero _ hd))
  have ht := le_degree_of_ne_zero hn
  intro he
  rw [he] at ht
  norm_num at ht

end J2.ThreeEightyFour.Triad
