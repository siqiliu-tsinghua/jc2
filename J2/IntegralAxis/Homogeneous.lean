module

public import J2.IntegralAxis.Reduce

/-! # The weighted homogeneous cubic variation over a coefficient ring -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis
open Polynomial GD Good

variable {K : Type*} [Field K] {P Q : Plane K} {p k n : ℕ} {J j h v w s u a b c d r t : K}
    {R A B F G H I M N U V W T : Polynomial K}
variable {m i l q : ℕ} {f g z e φ ψ : Polynomial K}
local notation "D" => GD.radial

section
variable {L S : Type*} [CommRing L] [CommRing S]

/-- The same operator over a coefficient ring, for transport through a valuation ring. -/
def act (k i : ℕ) (s u : L) (f : Polynomial L) :=
  C s*((i:Polynomial L)*f-X*derivative f)+X*(C u*((k:Polynomial L)*f-X*derivative f))

def law (k : ℕ) (s u a b c : L) (φ : Polynomial L) :=
  X*act k (2*k) s u (act k k s u (act k 0 s u φ))-
    (C a*act k 0 1 0 φ+X*act k 0 b c φ)

theorem act_map (ρ : L →+* S) (k i : ℕ) (s u : L) (f : Polynomial L) :
    (act k i s u f).map ρ = act k i (ρ s) (ρ u) (f.map ρ) := by
  simp only [act,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,map_C,map_X,
    Polynomial.map_natCast,derivative_map]

theorem law_map (ρ : L →+* S) (k : ℕ) (s u a b c : L) (φ : Polynomial L) :
    (law k s u a b c φ).map ρ = law k (ρ s) (ρ u) (ρ a) (ρ b) (ρ c) (φ.map ρ) := by
  simp only [law,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,act_map,
    map_X,map_C,map_one,map_zero]

end

theorem law_eq (k : ℕ) (s u a b c : K) (φ : Polynomial K) :
    law k s u a b c φ = X*cubeFlow k s u φ-RHS k a b c φ := rfl

theorem spin_scale (k i : ℕ) (s u r t : K) (φ : Polynomial K) :
    spin k i (s*r) (u*r) (C t*φ) = C (r*t)*spin k i s u φ := by
  simp only [spin,GD.radial,derivative_C_mul,map_mul]
  ring

theorem law_scale (k : ℕ) (s u a b c d : K) (φ : Polynomial K) :
    law k (s*d) (u*d) (a*d^3) (b*d^3) (c*d^3) φ = C (d^3)*law k s u a b c φ := by
  have hl (u v r : K) :
      spin k 0 (u*r) (v*r) φ = C r*spin k 0 u v φ := by
    simpa using spin_scale k 0 u v r 1 φ
  rw [law_eq,law_eq,cubeFlow,cubeFlow,hl,spin_scale,spin_scale,RHS,RHS,hl]
  simp only [map_mul,map_pow]
  ring

theorem spin_dilate (k i : ℕ) (s u r : K) (φ : Polynomial K) :
    Good.dilate r (spin k i s u φ) = spin k i s (u*r) (Good.dilate r φ) := by
  simp only [spin,GD.radial,map_add,map_sub,map_mul,map_natCast,dilate_X,dilate_C,derivative_dilate]
  ring

theorem law_dilate (hr : r ≠ 0) (k : ℕ) (s u a b c : K) (φ : Polynomial K) :
    Good.dilate r (law k s u a b c φ) =
      C r*law k s (u*r) (a/r) b (c*r) (Good.dilate r φ) := by
  simp only [law_eq,cubeFlow,RHS,map_sub,map_mul,map_add,spin_dilate,dilate_X,dilate_C,zero_mul]
  have he : C r*C (a/r) = C a := by rw [← map_mul,mul_div_cancel₀ _ hr]
  linear_combination spin k 0 1 0 (Good.dilate r φ)*he

theorem law_congr (he : Agree q f g) (k : ℕ) (s u a b c : K) :
    Agree q (law k s u a b c f) (law k s u a b c g) :=
  ((Agree.refl X).mul (spin_congr (spin_congr (spin_congr he _ _ _ _) _ _ _ _) _ _ _ _)).sub
    (((Agree.refl _).mul (spin_congr he _ _ _ _)).add ((Agree.refl X).mul (spin_congr he _ _ _ _)))

end J2.IntegralAxis
