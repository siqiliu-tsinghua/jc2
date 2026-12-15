module

public import J2.DoubleSeven.Direct

/-! # Closing the symmetric and nonsymmetric cubic cases together -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {F G H f p : K[X]} {P Q Z W : Plane K}
    {r s u v a c d h l q t e k x y i₀ i₁ i₂ A α J j w₀ w₁ π₀ π₁ ν₀ ν₁ : K}

namespace Extra

variable (g : Pair P Q W f J a c (cubic c i₀ i₁ i₂)) (z : Clearing P Q Z)
    (o : Rows Z α F G H)

theorem raw (b : Pattern F G H a c d h r u l s v q t)
    (g : Pair P Q W f J a c (cubic c i₀ i₁ i₂)) (z : Clearing P Q Z) (o : Rows Z α F G H) :
    CubicRows c d h i₀ i₁ i₂ r u l t :=
  ⟨first_eq g z o b,second_eq g z o b,next_eq g z o b,square_eq g z o b,third_eq g z o b⟩

theorem odd (b : Pattern F G H a (1/2) d (-d) r r l s (-s) (-t/2) t)
    (g : Pair P Q W f J a (1/2) (cubic (1/2) 0 i₁ 0))
    (z : Clearing P Q Z) (o : Rows Z α F G H) : Balanced.expr d i₁ r l s t = 0 := by
  have he := observe_zero g z o b
  rw [Balanced.shift,Balanced.block_eq,Balanced.middle_eq,Balanced.quad_eq,
    Balanced.third_eq] at he
  rw [← Balanced.read,he,mul_zero]

open Good IsLocalRing

include g z o in
theorem impossible {B : ValuationSubring K} [CharP (ResidueField B) 5189] {i m : Fin 5}
    (b : Pattern F G H a c d (d*h) (d^2*(r-1)) (d^2*h^2*(u-1)) (d^2*l)
      (d^3*(s-3*r+2)) (d^3*h^3*(v-3*u+2)) (d^3*q) (d^3*t))
    (w : Coupled h r s u v x y l q t w₀ w₁)
    (g₀ : Chosen B i π₀ ν₀ r s) (g₁ : Chosen B m π₁ ν₁ u v)
    (ht : (ν₀/π₀^5)*h^3 = -(ν₁/π₁^5)) (hd : d ≠ 0) (he : d*e = 1)
    (hx : x = e*(c-1)-l) (hy : y = h*(e*(c-1)+e)-l) : False := by
  have f₀ := raw b g z o
  obtain ⟨k,A,j₀⟩ := f₀.normal hd he (g₀.separate g₁ ht) g₀.nonzero hx hy
  obtain ⟨_,_,_,hk,_,hxy⟩ := j₀.symmetric w g₀ g₁ ht
  obtain ⟨hh,rfl,rfl,hc,hi⟩ := j₀.center w g₀ g₁ ht (right_ne_zero_of_mul_eq_one he) hx hy
  subst h k y c i₀
  apply j₀.mirror w g₀
  apply j₀.direct hd he
  have hq := reflect w ((red_den g₀.first).ne g₀.den)
  rw [hq,show d^3*(-t/2) = -(d^3*t)/2 by ring] at b
  norm_num at b f₀
  obtain ⟨rfl,rfl⟩ := f₀.centered hd
  exact odd b g z o

end Extra

end J2.DoubleSeven
