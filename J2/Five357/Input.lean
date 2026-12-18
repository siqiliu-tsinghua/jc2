module

public import J2.Cover.Full
public import J2.Cover.Orbit
public import J2.Poles.Forced
public import J2.Poles.ClockTwo
public import J2.Sixfold.Shift

/-! # The quintuple point and the regular light point in degree 357 -/

@[expose] public section
noncomputable section
namespace J2.Five357
open Residue Poles
open MvPolynomial hiding X

variable {K : Type*} [Field K] {P Q R H : Plane K} {z J β a b : K} {E n : ℕ}

/-- The light point has a regular chart of width three. Its linear and quadratic
coefficients record translations made on the opposite side. -/
def lightY (β a b : K) := y K - C β + C a*x K + C b*x K^2

def Light (E : ℕ) (P : Plane K) (β a b : K) : Prop :=
  Bound (inward 3 1) (subst (x K) (lightY β a b) P) (-↑E)

def adjust (j n : ℕ) (a c : K) := if n = j then a-c else a

theorem Light.shift (h : Light E P β a b) (hn : 0 < n) (c : K) :
    Light E (subst (x K) (shiftY n c) P) β (adjust 1 n a c) (adjust 2 n b c) := by
  unfold Light at *
  rw [subst_subst,subst_x,shiftY,map_add,map_mul,map_pow,subst_x,subst_y,subst_C]
  rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl|rfl|hn
  · convert h using 3
    simp only [adjust,lightY,ite_true,show (1:ℕ) ≠ 2 by decide,ite_false,map_sub]
    ring
  · convert h using 3
    simp only [adjust,lightY,ite_true,show (2:ℕ) ≠ 1 by decide,ite_false,map_sub]
    ring
  have hs := h.subst (bound_x K _) (bound_shiftY (w := inward 3 1) (n := n)
    (by simp; omega) c)
  rw [subst_subst,subst_x] at hs
  convert hs using 3
  simp only [adjust,ite_eq_right (show n ≠ 1 by omega),ite_eq_right (show n ≠ 2 by omega),lightY,
    shiftY,map_sub,map_add,map_mul,map_pow,subst_C,subst_x,subst_y]
  ring

theorem light_center (h : Bound (inward 3 1) P (-↑E)) (β : K) :
    Light E (center β P) β 0 0 := by
  simpa [Light,lightY,center,subst_subst] using h

open Polynomial in
abbrev Heavy (P Q R : Plane K) (β J : K) :=
  Data 7 17 3 2 6 4 P Q R (X^5*(X+Polynomial.C β)) J

structure Input (P Q R : Plane K) (β J : K) : Prop where
  data : Heavy P Q R β J
  nz : β ≠ 0
  light : ∃ a b : K, Light 21 P β a b ∧ Light 51 Q β a b

theorem Input.shift (h : Input P Q R β J) (hn : 0 < n) (hn' : n ≤ 4) (c : K) :
    Input (subst (x K) (shiftY n c) P) (subst (x K) (shiftY n c) Q)
      (subst (x K) (shiftY n c) R) β J := by
  obtain ⟨a,b,hp,hq⟩ := h.light
  exact ⟨h.data.shear hn hn' c,h.nz,_,_,hp.shift hn c,hq.shift hn c⟩

variable [CharZero K] [IsAlgClosed K]

open Polynomial in
theorem input (h : Branch P Q H z 21 7 17 15 6 3 1 3 2 5) :
    ∃ (U V R : Plane K) (β J : K), Input U V R β J := by
  obtain ⟨u,v,R,J,g⟩ := Cover.full_coordinates h (γ := 4) rfl rfl
  obtain ⟨β,hβ,ht,_⟩ := Cover.orbit h
  have he := two_roots (a := 1) (b := 5) g.monic hβ g.degree
    (by have := Cover.positive_zero h; omega) (ht β rfl)
  have hg := g.translate β
  rw [he,pow_one,mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,
    mul_comm (X+Polynomial.C β)] at hg
  exact ⟨_,_,_,_,_,hg,hβ,0,0,light_center (Cover.original_bound h.leading_left.bound u) β,
    light_center (Cover.original_bound h.leading_right.bound v) β⟩

omit [CharZero K] [IsAlgClosed K] in
open Polynomial in
theorem order (hβ : β ≠ 0) : (X^5*(X+Polynomial.C β)).rootMultiplicity 0 = 5 := by
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (monic_X_add_C β).ne_zero),
    order_pow X_ne_zero,row_order_zero,natTrailingDegree_X,mul_one,
    rootMultiplicity_eq_zero (by simp [IsRoot,hβ]),add_zero]

theorem Input.terminal (h : Input P Q R β J) : Tie P Q 7 17 5 10 17 := by
  obtain ⟨_,_,path,_,t⟩ := (h.data.at_zero (order h.nz) (by decide)).forced
    (a := 10) (b := 17) (by decide +kernel) (by decide) rfl
  obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
  exact t

end J2.Five357
