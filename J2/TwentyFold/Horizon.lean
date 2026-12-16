module

public import J2.TwentyFold.Stage
public import J2.TwoRoots.Estimate

/-! # Cancellation in the original coordinates at the inverted variable -/

@[expose] public section
noncomputable section
namespace J2.TwentyFold
open MvPolynomial TwoRoots Residue Poles

variable {K : Type*} [Field K] {P Q U V W : Plane K} {A B H R T : Polynomial K}
    {a b c d e j u v z w : K} {i k l m n r : ℕ}

local notation "ω" => dir 1 0

def short (u a : K) : Plane K := y K+C a*x K^2-C (a*u)*x K

def denom (c u a : K) : Plane K := y K+along (offset c u a)

theorem short_bound (u a : K) : Bound ω (short u a) 2 :=
  (((bound_y K _).mono (by decide)).add
    ((((bound_x K _).pow 2).C_mul a).mono (by decide))).sub
      (((bound_x K _).C_mul _).mono (by decide))

theorem denom_eq (c u a : K) :
    denom c u a = C c*(x K+C u)*x K^3+short u a := by
  simp only [denom,short,offset,map_add,map_mul,map_sub,map_pow,along_X,along_C]
  ring

theorem denom_top (hc : c ≠ 0) (u a : K) : Top ω (denom c u a) 4 := by
  have hl : Bound ω (C (c*u)*x K^3+short u a) 3 :=
    ((((bound_x K _).pow 3).C_mul _).mono (by decide)).add ((short_bound _ _).mono (by decide))
  have ht : Top ω (C c*x K^4) 4 := top_C_X_pow _ hc 4
  rw [denom_eq,show C c*(x K+C u)*x K^3+short u a =
      C c*x K^4 + (C (c*u)*x K^3+short u a) by rw [map_mul]; ring]
  refine ⟨ht.bound.add (hl.mono (by decide)),?_⟩
  rw [map_add,hl.face_zero (by decide),add_zero]
  exact ht.ne

theorem return_numerator (h : z*c = -1) (u a : K) :
    Bound ω (C z*denom c u a^2 + (x K+C u)*x K^3*denom c u a+C a*x K^6) 4 := by
  have he : C z*C c = (-1:Plane K) := by rw [← map_mul,h,map_neg,map_one]
  have hx : C z*denom c u a^2+(x K+C u)*x K^3*denom c u a+C a*x K^6 =
      C z*short u a^2 - y K*(x K+C u)*x K^3 + C (a*u^2)*x K^4 := by
    rw [denom_eq]
    unfold short
    simp only [map_mul,map_pow]
    linear_combination ((x K+C u)*x K^3*(C c*(x K+C u)*x K^3+
      2*(y K+C a*x K^2-C a*C u*x K)))*he
  have hb : Bound ω (x K+C u) 1 := (bound_x K _).add ((bound_C _ _).mono (by decide))
  rw [hx]
  exact (((((short_bound _ _).pow 2).C_mul z).mono (by decide)).sub
    ((((bound_y K _).mul hb).mul ((bound_x K _).pow 3)).mono (by decide))).add
      ((((bound_x K _).pow 4).C_mul _).mono (by decide))

abbrev coord (c u a : K) := (embed K (x K))^3 / embed K (denom c u a)

theorem return_bound (h : z*c = -1) (u a : K) :
    RatBound ω (coord c u a) (-1) ∧
      RatBound ω (base K z + coord c u a*(embed K (x K)+base K u)+
        base K a*coord c u a^2) (-4) := by
  have htop := denom_top (right_ne_zero_of_mul (h.trans_ne (by simp))) u a
  have hn : embed K (denom c u a) ≠ 0 := (map_ne_zero_iff _ (inj K)).mpr htop.nonzero
  refine ⟨(RatBound.of_poly (bound_x K ω)).pow 3 |>.div htop,?_⟩
  have hr := (RatBound.of_poly (return_numerator h u a)).div (htop.pow 2)
  rw [map_pow] at hr
  have he : base K z + coord c u a*(embed K (x K)+base K u)+base K a*coord c u a^2 =
      embed K (C z*denom c u a^2 + (x K+C u)*x K^3*denom c u a+C a*x K^6) /
        embed K (denom c u a)^2 := by
    unfold coord base
    simp only [RingHom.comp_apply,map_add,map_mul,map_pow]
    field_simp
  rw [he]
  exact hr

end J2.TwentyFold
