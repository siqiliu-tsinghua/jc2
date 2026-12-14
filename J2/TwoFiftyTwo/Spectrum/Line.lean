module

public import J2.TwoFiftyTwo.Spectrum.Middle

/-! # The section that cancels the two polar terms -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Spectrum
open MvPolynomial TwoRoots Residue Cover

variable {K : Type*} [Field K] {P Q H U V : Plane K} {r m : ℕ}
    {z β c d J : K}
    {a e : K} {L : Type*} [Field L] {u v : L}

structure Fit (β a c d e : K) : Prop where
  inv : β*a = -1
  slope : e = β*(c+d)*c

def line (a c e : K) : Plane K := C a+C c*x K+C e*x K^2+x K^3*y K

def den (a c d e : K) : Plane K := line a c e*(line a c e+C d*x K)

def tail (β c d e : K) : Plane K :=
  C β*(C c+C e*x K+x K^2*y K+C c+C d)*(C e+x K*y K)-y K

def second (β a c d e : K) : Plane K := den a c d e^2*tail β c d e

theorem line_border (a c e : K) : border (line a c e) = Polynomial.C a := by
  simp [line,border_x]

theorem den_border (a c d e : K) : border (den a c d e) = Polynomial.C a^2 := by
  simp [den,line_border,border_x,pow_two]

variable (h : Fit β a c d e)
include h

theorem Fit.an : a ≠ 0 := fun he => by have := h.inv; simp [he] at this

theorem Fit.first : embed K (line a c e) ≠ 0 :=
  (OnAxis.poly _).ne (by rw [line_border]; exact Polynomial.C_ne_zero.mpr h.an)

theorem Fit.dn : border (den a c d e) ≠ 0 := by
  rw [den_border]; exact pow_ne_zero _ (Polynomial.C_ne_zero.mpr h.an)

theorem Fit.nonzero : embed K (den a c d e) ≠ 0 := (OnAxis.poly _).ne h.dn

theorem Fit.regular :
    (line a c e+C d*x K)*(1+C β*line a c e)+C c*x K = x K^3*tail β c d e := by
  have hv := congrArg (C : K →+* Plane K) h.inv
  have hw := congrArg (C : K →+* Plane K) h.slope
  rw [map_mul,map_neg,map_one] at hv
  rw [map_mul,map_mul,map_add] at hw
  unfold tail line
  linear_combination (C a+2*(C c*x K+C e*x K^2+x K^3*y K)+C d*x K)*hv-x K^2*hw

omit h in
theorem coordinates {Z A D T B W L : K} (hz : Z ≠ 0) (ha : A ≠ 0)
    (hd : W ≠ 0) (hw : W = A*(A+D*Z))
    (ht : (A+D*Z)*(1+B*A)+L*Z = Z^3*T) :
    let t := A^2*Z⁻¹+D*A
    t ≠ 0 ∧ t⁻¹ = Z/W ∧ t^3*(A⁻¹+L*t⁻¹+B) = W^2*T := by
  have hv : A^2*Z⁻¹+D*A = W/Z := by rw [hw]; field_simp
  dsimp only
  rw [hv,inv_div]
  refine ⟨div_ne_zero hd hz,rfl,?_⟩
  have hn : A+D*Z ≠ 0 := right_ne_zero_of_mul (hw ▸ hd)
  rw [hw]
  field_simp
  linear_combination ht

def pad (m : ℕ) (a c d e : K) (U : Plane K) :=
  subst (x K) (line a c e) (ThreeFives.pole m (middle m d U))

def evaluation (β a c d e : K) :=
  atPair (base K) (embed K (x K)/embed K (den a c d e)) (embed K (second β a c d e))

theorem Fit.pad_at (g : Side P r β c d) :
    embed K (pad (r*3) a c d e (moved (r*3) β c P)) =
      embed K (x K)^(r*3)*evaluation β a c d e P := by
  have ht := congrArg (embed K) h.regular
  simp only [map_mul,map_add,map_one,map_pow] at ht
  have hw : embed K (den a c d e) =
      embed K (line a c e)*(embed K (line a c e)+embed K (C d)*embed K (x K)) := by
    rw [den,map_mul,map_add,map_mul]
  obtain ⟨hn,he,hs⟩ := coordinates (sx_ne K) h.first h.nonzero hw ht
  rw [pad,map_subst,ThreeFives.pole_at (middle_height _ _ _) _ (sx_ne K)]
  change _ = _ * atPair (base K) _ _ P
  rw [g.middle_at (base K) h.first hn]
  dsimp only [base,RingHom.comp_apply,second]
  rw [hs,he,map_mul,map_pow]

theorem Fit.exists_output (g : Side P r β c d) :
    ∃ U, pad (r*3) a c d e (moved (r*3) β c P) = x K^(r*3)*U ∧
      embed K U = evaluation β a c d e P := by
  have he := h.pad_at g
  have hu := OnAxis.poly (den a c d e)
  rw [den_border,← map_pow] at hu
  have hv := OnAxis.xzero.mul (hu.inv (pow_ne_zero _ h.an))
  rw [← div_eq_mul_inv] at hv
  obtain ⟨_,hp⟩ := hv.evaluate (OnAxis.poly (second β a c d e)) P
  obtain ⟨T,ht⟩ := hp.integral he
  exact ⟨T,inj K (by rw [map_mul,map_pow,ht,he]; rfl),ht⟩

end J2.TwoFiftyTwo.Spectrum
