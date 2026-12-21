module

public import J2.TwentyFour396.LayerRead
import J2.Poles.NestedSplit

/-! # Initial polynomials at T = 0 -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open Polynomial Cluster Residue Poles

variable {K : Type*} [Field K] {P Q H : Plane K} {f L : K[X]} {a w α J β : K} {r : ℕ}

def lifted (α : K) (r : ℕ) (P : Plane K) :=
  MvPolynomial.C α * focus 1 3 (24*r) P

def unitAt (a w : K) := ((1-w)⁻¹ : K)*(a^9)⁻¹

def normal (α a w : K) (r : ℕ) := α*unitAt a w^r

theorem normal_ne (hα : α ≠ 0) (ha : a ≠ 0) (hw : w ≠ 1) (r : ℕ) :
    normal α a w r ≠ 0 :=
  mul_ne_zero hα (pow_ne_zero _ (mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hw.symm))
    (inv_ne_zero (pow_ne_zero _ ha))))

theorem Stage.childFace [CharZero K] (h : Stage P Q H f L J β) (b : K) :
    ∃ α γ J' : K, α ≠ 0 ∧ γ ≠ 0 ∧ Face 3 4 3 5 24
      (lifted α 3 (center β (slide b P))) (lifted γ 4 (center β (slide b Q)))
      (GD.unitLeading (col H)) J' := by
  obtain ⟨α,γ,J',ha,hg,g⟩ := normalized_child (h.toFace.chart h.site (by decide)) h.tie h.cut h.split
  have ht := g.shear b (i := 2) (by decide)
  rw [map_mul,map_mul,subst_C,subst_C] at ht
  refine ⟨α,γ,J',ha,hg,?_⟩
  rw [lifted,lifted,center_slide,center_slide,slide_focus (r := 3) h.tie.first,
    slide_focus (r := 4) h.tie.second]
  exact ht

theorem cover_border (P : Plane K) :
    border (subst (x K*y K) (y K^3) P) = expand K 3 (border P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p j ih =>
    rw [map_mul,map_mul,map_mul,map_mul,ih]
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl|rfl
    · change _ * border (subst _ _ (x K)) = _ * expand K 3 (border (x K))
      simp
    · change _ * border (subst _ _ (y K)) = _ * expand K 3 (border (y K))
      simp

def initial (a w : K) := (X : K[X])*(X-C a)^7*(X-C (a*w))

theorem Span.raw_border (g : Span P r) (hf : border (lifted α r P) = pair a w^r) :
    C α*border (raw r P) = initial a w^r := by
  apply expand_injective (by decide : 0 < 3)
  rw [map_mul,expand_C,← cover_border,g.cover,map_mul,map_pow,border_y,
    mul_left_comm,← border_C,← map_mul]
  rw [map_mul,border_C,show C α * border (focus 1 3 (24*r) P) = pair a w^r by
    rwa [lifted,map_mul,border_C] at hf]
  rw [initial,map_pow,map_mul,map_mul,map_pow,map_sub,map_sub,expand_X,expand_C,
    expand_C,pair,pow_mul,mul_pow,mul_pow,mul_pow]
  ring

theorem initial_comp (ha : a ≠ 0) (hw : w ≠ 1) :
    C (unitAt a w)*(initial a w).comp (C a*(X+1)) = X^7*joint (1-w)⁻¹ := by
  have he : C (unitAt a w)*C a^9 = C (1-w)⁻¹ := by
    rw [← map_pow,← map_mul,unitAt,mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ ha),mul_one]
  have ht : C (1-w)⁻¹*(1-C w) = (1:K[X]) := by
    rw [← map_one C,← map_sub,← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr hw.symm),map_one]
  rw [initial,mul_comp,mul_comp,X_comp,pow_comp,sub_comp,sub_comp,X_comp,C_comp,C_comp,
    map_mul (C : K →+* K[X]) a w,joint,map_add,map_one]
  rw [show C a*(X+1)-C a = C a*X by ring,show C a*(X+1)-C a*C w = C a*(1-C w+X) by ring]
  linear_combination (X+1)*X^7*(1-C w+X)*he + (X+1)*X^7*ht

theorem Span.panel_border (g : Span P r) (hf : border (lifted α r P) = pair a w^r)
    (ha : a ≠ 0) (hw : w ≠ 1) (h D : K) :
    border (panel a h D (normal α a w r) r P) = X^(7*r)*joint (1-w)⁻¹^r := by
  have he := congrArg (fun p : K[X] => p.comp (C a*(X+1))) (g.raw_border hf)
  rw [mul_comp,C_comp,pow_comp] at he
  have hb : border (adjust a h D) = C a*(X+1) := by simp [adjust]
  rw [panel,map_mul,border_C,border_subst,hb,normal,map_mul,map_pow,mul_comm (C α),
    mul_assoc,he,← mul_pow,initial_comp ha hw,mul_pow,pow_mul]

end J2.TwentyFour396
