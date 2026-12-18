module

public import J2.Small360.Contact

/-! # A shared scalar in the top coefficient of each terminal clock -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial
open scoped Classical

variable {K : Type*} [Field K] {P Q W U V : Plane K}
    {f g j p q l : K[X]} {a b c d E F A B D G L H T : ℤ} {u v z : K}
    {n r k m i : ℕ}

namespace Ray
variable (h : Ray P E c f)
include h

theorem match_leads (t : Layer 0 1 E P E f)
    (k : Layer 0 1 F Q B g) (w : Layer 0 1 G W D j)
    (q₁ : Layer h.a h.b F (h.pull Q) H q)
    (w₁ : Layer h.a h.b G (h.pull W) L l)
    (hq : h.b*B = H+h.a*q.natDegree) (hl : h.b*D = L+h.a*l.natDegree)
    (eq : 3*E+5*B = 5*D) (eq' : 3*h.A+5*H = 5*L)
    (he : f^3*g^5 = C u*j^5) :
    h.p.leadingCoeff^3*q.leadingCoeff^5 = u*l.leadingCoeff^5 := by
  have hp := h.height
  have dL : ((h.p^3*q^5).natDegree:ℤ) = 3*h.p.natDegree+5*(q.natDegree:ℤ) := by
    rw [natDegree_mul (pow_ne_zero _ (h.row.ne h.bp)) (pow_ne_zero _ (q₁.ne h.bp)),
      natDegree_pow,natDegree_pow]
    push_cast
    ring
  have dR : ((l^5).natDegree:ℤ) = 5*l.natDegree := by rw [natDegree_pow]; push_cast; ring
  have hw : h.b*((3:ℕ)*E+(5:ℕ)*B) = (3:ℕ)*h.A+(5:ℕ)*H+h.a*(h.p^3*q^5).natDegree := by
    rw [dL]
    push_cast
    linear_combination -3*hp + 5*hq
  have hy : h.b*((5:ℕ)*D) = (5:ℕ)*L+h.a*(l^5).natDegree := by
    rw [dR]
    push_cast
    linear_combination 5*hl
  have hx : (h.p^3*q^5).natDegree = (l^5).natDegree := by
    apply Int.ofNat_inj.mp
    apply mul_left_cancel₀ h.ap.ne'
    push_cast at hw hy
    linear_combination -hw + hy + h.b*eq - eq'
  have c₁ := contact (((translate t h.shift).pow 3).mul ((translate k h.shift).pow 5))
    ((h.row.pow 3).mul (q₁.pow 5)) h.bp hw
  have c₂ := contact ((translate w h.shift).pow 5) (w₁.pow 5) h.bp hy
  rw [← pow_comp,← pow_comp,← mul_comp] at c₁
  rw [← pow_comp] at c₂
  rw [he,mul_comp,C_comp,coeff_C_mul,coeff_natDegree,hx,c₂,coeff_natDegree,
    leadingCoeff_pow,leadingCoeff_mul,leadingCoeff_pow,leadingCoeff_pow] at c₁
  exact c₁.symm

end Ray

end J2.Small360
