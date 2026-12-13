module

public import J2.TwoSeven.End
public import J2.TwoSeven.Coordinates

/-! # Reading the rational change on the two finite charts -/

@[expose] public section
noncomputable section
namespace J2.TwoSeven
open TwoRoots
section
open MvPolynomial

variable {K : Type*} [Field K] {P : Plane K} {t z b : K} {e : ℕ} {B : Polynomial K}

def factor (t : K) := line K * C t⁻¹
def offset (t z : K) (B : Polynomial K) :=
  C t^4*num B - C z*line K^4
def remote (t z : K) (B : Polynomial K) :=
  C t^4*num B - C z*(line K*x K)^4

theorem base_ne (ht : t ≠ 0) : base K t ≠ 0 := (map_ne_zero_iff _ (base K).injective).mpr ht

theorem first_ne (ht : t ≠ 0) : first t ≠ 0 :=
  div_ne_zero (mul_ne_zero (base_ne ht) (sx_ne K)) (L_ne K)

theorem map_factor (t : K) : embed K (factor t) = L K / base K t := by
  rw [factor,map_mul,div_eq_mul_inv,← map_inv₀]
  rfl

theorem shifted_at (h : EndData P e z b) {v r Y : RatPlane K} (hv : v ≠ 0)
    (hr : r + base K z = v^4*Y) :
    atPair (base K) v r (shifted e z P) = v^(4*e)*atPair (base K) v Y P := by
  rw [shifted,centerFace,at_subst,at_x,map_add,at_y,at_C,hr,at_reindex h.before _ hv,
    mixed_zero,mixed_one,neg_neg,zpow_one,zpow_natCast,zpow_neg]
  norm_num
  simp [inv_mul_cancel_left₀ (pow_ne_zero 4 hv)]

theorem EndData.left (h : EndData P e z b) (ht : t ≠ 0) (B : Polynomial K) :
    pull t B e P = embed K (factor t)^(4*e) *
      atPair (base K) (first t) (embed K (offset t z B)/L K^4) (shifted e z P) := by
  have hx : u K ≠ 0 := sx_ne K
  have hl := L_ne K
  have hn := base_ne ht
  have hr : embed K (offset t z B)/L K^4 + base K z = first t^4*second B := by
    rw [offset,map_sub,map_mul,map_mul,map_pow,map_pow,first,second]
    change (base K t^4*_ - base K z*L K^4)/L K^4 + _ = _
    field_simp
    ring
  rw [shifted_at h (first_ne ht) hr,← mul_assoc,← mul_pow,map_factor,first,pull,first]
  have he : L K/base K t * (base K t*u K/L K) = u K := by field_simp
  rw [he]

theorem EndData.right (h : EndData (translateX t P) e z b) (ht : t ≠ 0) (B : Polynomial K) :
    pull t B e P = embed K (factor t*x K)^(4*e) *
      atPair (base K) (base K t / L K) (embed K (remote t z B)/embed K (line K*x K)^4)
        (shifted e z (translateX t P)) := by
  have hx : u K ≠ 0 := sx_ne K
  have hl := L_ne K
  have hn := base_ne ht
  have hr : embed K (remote t z B)/embed K (line K*x K)^4 + base K z =
      (base K t/L K)^4*second B := by
    simp only [remote,map_sub,map_mul,map_pow,second]
    change (base K t^4*_ - base K z*(L K*u K)^4)/(L K*u K)^4 + _ = _
    field_simp
    ring
  have he : L K/base K t * u K * (base K t / L K) = u K := by field_simp
  have hf : base K t/L K + base K t = first t := by
    rw [first]
    field_simp
    rw [show L K = u K-1 by simp [L,u,line]]
    ring
  rw [shifted_at h (div_ne_zero hn hl) hr,← mul_assoc,← mul_pow,map_mul,map_factor,
    show embed K (x K) = u K from rfl,he,translateX,at_subst,map_add,at_x,at_C,at_y,hf]
  rfl

theorem offset_border (hb : t^4*B.eval 0 = z) :
    border (offset t z B) = Polynomial.C (-t^4)*Polynomial.X := by
  simp only [offset,num,map_sub,map_add,map_mul,border_C,map_pow,border_along,border_y,
    line_border,← hb,map_neg]
  ring

theorem EndData.reduces (h : EndData P e z b) (ht : t ≠ 0) (hb : t^4*B.eval 0 = z) :
    Reduces (line K) (pull t B e P) (border (factor t^(4*e)) *
      (border (shifted e z P)).comp (Polynomial.C (-t^4)*Polynomial.X)) := by
  have hf : Reduces (line K) (first t) 0 := by
    refine ⟨1,C t*x K,?_,by simp⟩
    rw [pow_one,first,mul_div_cancel₀ _ (L_ne K),map_mul]
    rfl
  have hg : Reduces (line K) (embed K (offset t z B)/L K^4) (Polynomial.C (-t^4)*Polynomial.X) :=
    ⟨4,_,mul_div_cancel₀ _ (pow_ne_zero 4 (L_ne K)),by rw [offset_border hb,line_border]; norm_num⟩
  rw [h.left ht,← map_pow]
  exact (Reduces.of_poly _ _).mul (hf.subst hg _)

end
variable {K : Type*} [Field K] {P : Plane K} {t z b : K} {e : ℕ} {B : Polynomial K}
open Polynomial

theorem initial (t : K) (hb : b ≠ 0) :
    (X^7*(X-C b)).comp (C (-t^4)*X) =
      C ((-t^4)^7*(-b))*(X^7*(1+C (t^4/b)*X)) := by
  have he : C (t^4/b)*C b = C t^4 := by rw [← map_mul,div_mul_cancel₀ _ hb,map_pow]
  rw [mul_comp,pow_comp,sub_comp,X_comp,C_comp]
  simp only [map_mul,map_pow,map_neg]
  linear_combination -(C t)^28 * X^8 * he

theorem EndData.glue (h : EndData P e z b) (ht : t ≠ 0) (hb : b ≠ 0)
    (hz : t^4*B.eval 0 = z) (hc : Clears (x K) (pull t B e P)) :
    ∃ (U : Plane K) (a : K), embed K U = pull t B e P ∧ a ≠ 0 ∧
      border U = C a * (X^7*(1+C (t^4/b)*X))^e := by
  have hr := h.reduces ht hz
  have ho : IsCoprime (x K) (line K) := ⟨1,-1,by unfold line; ring⟩
  obtain ⟨U,hU⟩ := hc.glue hr.clears ho
  rw [← hU] at hr
  obtain ⟨a,ha,he⟩ := h.edge
  have hd := hr.value (by rw [line_border]; exact neg_ne_zero.mpr one_ne_zero)
  have hf : border (factor t) = C (-t⁻¹) := by rw [factor,map_mul,line_border,border_C,map_neg]; ring
  rw [he,map_pow,hf,mul_comp,C_comp,pow_comp,initial t hb,mul_pow,
    ← map_pow,← map_pow,← mul_assoc,← mul_assoc,← map_mul,← map_mul] at hd
  refine ⟨U,_,hU,?_,hd⟩
  simp [ht,hb,ha]

end J2.TwoSeven
