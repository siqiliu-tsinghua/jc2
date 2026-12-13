module

public import J2.Residue.Mirror
public import J2.OneFortySeven.Scale

/-! # The contribution at a pole under diagonal changes of scale -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Residue

variable {K : Type*} [Field K] {P Q B R : Plane K} {m N i : ℕ}
    {t u a b z v w : K}

theorem scale_product {d : K} (h : a*b = d) (P Q : Plane K) (t u : K) :
    dilate t u a P*dilate t u b Q = dilate t u d (P*Q) := by
  rw [dilate,dilate,dilate,map_mul,mul_mul_mul_comm,← map_mul,h]

theorem scale_pad (P : Plane K) (t u a : K) (N : ℕ) :
    x K^N*dilate t u (a*t^N) P = dilate t u a (x K^N*P) := by
  rw [dilate,dilate,map_mul,map_mul,map_pow,map_pow,subst_x,mul_pow]
  ring

theorem coprime_scale {p q : Polynomial K} (h : IsCoprime p q) (ha : a ≠ 0) (hb : b ≠ 0) :
    IsCoprime (Polynomial.C a*p) (Polynomial.C b*q) := by
  obtain ⟨A,B,he⟩ := h
  refine ⟨Polynomial.C a⁻¹*A,Polynomial.C b⁻¹*B,?_⟩
  rw [mul_mul_mul_comm,mul_mul_mul_comm _ B,← map_mul,← map_mul,inv_mul_cancel₀ ha,
    inv_mul_cancel₀ hb,map_one,one_mul,one_mul,he]

theorem scale_monic (h : MonicY B m) (t : K) (hu : u ≠ 0) :
    MonicY (dilate t u (u^m)⁻¹ B) m := by
  refine ⟨h.bound.dilate _ _ _,?_⟩
  ext i
  rw [slice_coeff,entry_dilate,← slice_coeff,h.top]
  cases i with
  | zero => rw [pow_zero,one_mul,inv_mul_cancel₀ (pow_ne_zero _ hu),one_mul]
  | succ n => rw [Polynomial.coeff_one,ite_eq_right (by omega),mul_zero]

theorem Piece.scale (h : Piece P Q B R m N) (t : K) (hu : u ≠ 0) (ha : a ≠ 0) (b : K) :
    Piece (dilate t u a P) (dilate t u b Q) (dilate t u (u^m)⁻¹ B)
      (dilate t u (b/(a*u^m)) R) m N := by
  obtain ⟨V,H,Z,T,hc,hp,hq⟩ := h.data
  have hn := pow_ne_zero m hu
  refine ⟨scale_monic h.monic t hu,h.low.dilate _ _ _,dilate t u (a*u^m) V,
    dilate t u (b*u^m) H,dilate t u (a*t^N) Z,dilate t u (b*t^N) T,?_,?_,?_⟩
  · rw [border_dilate,border_dilate]
    exact coprime_scale (hc.map (Polynomial.compRingHom _)) (inv_ne_zero hn) (mul_ne_zero ha hn)
  · rw [scale_product (by field_simp : (u^m)⁻¹*(a*u^m) = a),scale_pad,hp]
    simp [dilate,mul_add]
  · rw [scale_product (div_mul_cancel₀ b (mul_ne_zero ha hn)),scale_product (mul_inv_cancel_right₀ hn b),
      scale_pad,hq]
    simp [dilate,mul_add]

theorem Value.unique (h : Value P Q m N i v) (g : Value P Q m N i w) (hi : i < N) : v = w := by
  obtain ⟨_,_,h₁,h₂,rfl⟩ := h
  obtain ⟨_,_,g₁,g₂,rfl⟩ := g
  have he := x_dvd_entry (h₁.unique g₁ (h₂.trans g₂.symm)) hi (m-1)
  rwa [entry_sub,sub_eq_zero] at he

theorem Value.scale (h : Value P Q m N i v) (hm : 0 < m) (hu : u ≠ 0) (ha : a ≠ 0)
    (he : b*t^i = a*u) : Value (dilate t u a P) (dilate t u b Q) m N i v := by
  obtain ⟨_,_,hw,hB,hR⟩ := h
  refine ⟨_,_,hw.scale t hu ha b,?_,?_⟩
  · rw [border_dilate,hB,Polynomial.pow_comp,Polynomial.X_comp,mul_pow,← map_pow,← mul_assoc,
      ← map_mul,inv_mul_cancel₀ (pow_ne_zero _ hu),map_one,one_mul]
  · rw [entry_dilate,div_mul_eq_mul_div,← mul_assoc,he,mul_assoc,← pow_succ',Nat.sub_add_cancel hm,
      div_self (mul_ne_zero ha (pow_ne_zero _ hu)),one_mul,hR]

theorem scale_center (P : Plane K) (t u a z : K) :
    dilate t u a (center (u*z) P) = center z (dilate t u a P) := by
  simp [center,dilate,subst_subst,mul_add]

end J2.Residue
