module

public import J2.Cover.Cyclic

/-! # Descent of a residue multiplied by a power of the orbit coordinate -/

@[expose] public section
noncomputable section
namespace J2.Cover
open Polynomial Residue

variable {K : Type*} [Field K] {P Q : Plane K}
    {u v E F i m N a : ℕ} {x y z w : K}

theorem relative {t h a b : K} (g : Value P Q m N i w) (hm : 0 < m)
    (hh : h ≠ 0) (ha : a ≠ 0) :
    Value (dilate t h a P) (dilate t h b Q) m N i (b*t^i/(a*h)*w) := by
  obtain ⟨_,_,hw,hB,hR⟩ := g
  refine ⟨_,_,hw.scale t hh ha b,?_,?_⟩
  · rw [border_dilate,hB,pow_comp,X_comp,mul_pow,← map_pow,← mul_assoc,
      ← map_mul,inv_mul_cancel₀ (pow_ne_zero _ hh),map_one,one_mul]
  rw [entry_dilate,hR,div_mul_eq_mul_div,
    show h^m = h*h^(m-1) by rw [← pow_succ',Nat.sub_add_cancel hm]]
  field_simp

theorem weighted_agree {j : ℕ} (hP : Character u v E P) (hQ : Character u v F Q)
    (hv : 0 < v) (ha : a*u ≡ 1 [MOD v]) (he : E+i ≡ F+u+u*j [MOD v])
    (hm : 0 < m) (hi : i < N) (hx : x ≠ 0) (hy : y^v = x^v)
    (h₁ : Value (center x P) (center x Q) m N i z)
    (h₂ : Value (center y P) (center y Q) m N i w) : x^j*z = y^j*w := by
  have hd : (y/x)^v = 1 := by rw [div_pow,hy,div_self (pow_ne_zero _ hx)]
  let t := (y/x)^a
  have ht : t^v = 1 := by rw [show t = _ from rfl,← pow_mul,mul_comm a,pow_mul,hd,one_pow]
  have hn : t ≠ 0 := fun he => one_ne_zero (ht.symm.trans (by rw [he,zero_pow hv.ne']))
  have hty : t^u*x = y := by
    unfold t
    rw [← pow_mul,unity hd ha,pow_one,div_mul_cancel₀ _ hx]
  have heq := unity ht he
  rw [pow_add,pow_add,pow_add,pow_mul] at heq
  rw [← hty] at h₂
  have hh := relative (t := t) (b := (t^F)⁻¹) h₂ hm
    (pow_ne_zero u hn) (inv_ne_zero (pow_ne_zero E hn))
  rw [scale_center,scale_center,hP t ht,hQ t ht] at hh
  have hrel : (t^F)⁻¹*t^i/((t^E)⁻¹*t^u) = (t^u)^j := by
    field_simp
    linear_combination heq
  rw [h₁.unique hh hi,hrel,← hty,mul_pow]
  ring

end J2.Cover
