module

public import J2.Fourteen360.Input

/-! # Keeping the original light point through translations on the opposite side -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open Residue Poles
open MvPolynomial hiding X

variable {K : Type*} [Field K] {P Q R H : Plane K} {z J β a b c : K} {E n : ℕ}

def lightY (β a b c : K) := y K - C β + C a*x K + C b*x K^2+C c*x K^3

def Light (E : ℕ) (P : Plane K) (β a b c : K) : Prop :=
  Bound (inward 4 1) (subst (x K) (lightY β a b c) P) (-↑E)

def adjust (j n : ℕ) (a c : K) := if n = j then a-c else a

theorem Light.shift (h : Light E P β a b c) (hn : 0 < n) (d : K) :
    Light E (subst (x K) (shiftY n d) P) β (adjust 1 n a d) (adjust 2 n b d) (adjust 3 n c d) := by
  unfold Light at *
  rw [subst_subst,subst_x,shiftY,map_add,map_mul,map_pow,subst_x,subst_y,subst_C]
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl|rfl|rfl|hn
  · convert h using 3
    simp [adjust,lightY,map_sub]
    ring
  · convert h using 3
    simp [adjust,lightY,map_sub]
    ring
  · convert h using 3
    simp [adjust,lightY,map_sub]
    ring
  have hs := h.subst (bound_x K _) (bound_shiftY (w := inward 4 1) (n := n)
    (by simp; omega) d)
  rw [subst_subst,subst_x] at hs
  convert hs using 3
  simp only [adjust,ite_eq_right (show n ≠ 1 by omega),ite_eq_right (show n ≠ 2 by omega),
    ite_eq_right (show n ≠ 3 by omega),lightY,
    shiftY,map_sub,map_add,map_mul,map_pow,subst_C,subst_x,subst_y]
  ring

theorem light_center (h : Bound (inward 4 1) P (-↑E)) (β : K) :
    Light E (center β P) β 0 0 0 := by
  simpa [Light,lightY,center,subst_subst] using h

open Polynomial in
abbrev Side (P Q R : Plane K) (β J : K) :=
  Data 3 5 8 3 16 5 P Q R (X^14*(X+Polynomial.C β)^2) J

structure Original (P Q R : Plane K) (β J : K) : Prop where
  data : Side P Q R β J
  nz : β ≠ 0
  light : ∃ a b c : K, Light 24 P β a b c

theorem Original.shift (h : Original P Q R β J) (hn : 0 < n) (hn' : n ≤ 5) (d : K) :
    Original (subst (x K) (shiftY n d) P) (subst (x K) (shiftY n d) Q)
      (subst (x K) (shiftY n d) R) β J := by
  obtain ⟨a,b,c,hp⟩ := h.light
  exact ⟨h.data.shear hn hn' d,h.nz,_,_,_,hp.shift hn d⟩

variable [CharZero K]

open Polynomial in
theorem original (h : Branch P Q H z 72 3 5 56 16 4 1 8 3 14) :
    ∃ (U V R : Plane K) (β J : K), Original U V R β J := by
  obtain ⟨u,v,R,J,g⟩ := Cover.full_coordinates h (γ := 5) rfl rfl
  have hx : (GD.unitLeading (col H)).rootMultiplicity (z^4) = 14 := by
    rw [GD.unit_order h.col_ne,h.col_order]
  have hn := pow_ne_zero 4 h.root_ne
  have hh := Cover.two_orders g.monic.ne_zero hn
  rw [hx,g.degree,GD.unit_order h.col_ne] at hh
  have := h.col_zero
  have hl : (GD.unitLeading (col H)).rootMultiplicity 0 = 2 := by
    rw [GD.unit_order h.col_ne]; omega
  have hg := g.translate (z^4)
  rw [two_roots g.monic hn g.degree hl hx,mul_comp,pow_comp,pow_comp,
    sub_comp,X_comp,C_comp,add_sub_cancel_right,mul_comm ((X+Polynomial.C (z^4))^2)] at hg
  exact ⟨_,_,_,_,_,hg,hn,0,0,0,light_center (Cover.original_bound h.leading_left.bound u) _⟩

end J2.Fourteen360
