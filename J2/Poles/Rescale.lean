module

public import J2.Poles.Face
public import J2.Good.Specialize
public import J2.Residue.Dilate

/-! # Scaling a full column while preserving its monic normalization -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial Residue

variable {K : Type*} [Field K] {P Q R : Plane K} {f S : Polynomial K} {J b : K}
    {r s c D B γ : ℕ}

def scaled (b : K) (B : ℕ) (f : Polynomial K) := C (b^B)⁻¹*Good.dilate b f

theorem scaled_degree (hb : b ≠ 0) (hd : f.natDegree = B) :
    (scaled b B f).natDegree = B := by
  rw [scaled,natDegree_C_mul (inv_ne_zero (pow_ne_zero _ hb))]
  apply le_antisymm ((Good.dilate_degree ..).trans_eq hd)
  by_cases h : f = 0
  · rw [h,natDegree_zero] at hd; omega
  apply le_natDegree_of_ne_zero
  rw [Good.coeff_dilate,← hd,coeff_natDegree]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr h) (pow_ne_zero _ hb)

theorem scaled_monic (hb : b ≠ 0) (hd : f.natDegree = B) (hm : f.Monic) :
    (scaled b B f).Monic := by
  rw [Monic,leadingCoeff,scaled_degree hb hd,scaled,coeff_C_mul,Good.coeff_dilate,
    ← hd,hm.coeff_natDegree,one_mul,inv_mul_cancel₀ (pow_ne_zero _ hb)]

theorem scaled_order_at (hb : b ≠ 0) (hf : f ≠ 0) (z : K) :
    (scaled b B f).rootMultiplicity z = f.rootMultiplicity (b*z) := by
  have hn : Good.dilate b f ≠ 0 := by
    intro he
    have hh := Good.coeff_dilate b f f.natDegree
    rw [he,coeff_zero,coeff_natDegree] at hh
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hf) (pow_ne_zero _ hb) hh.symm
  rw [scaled,mul_comm,scaled_order hn (inv_ne_zero (pow_ne_zero _ hb))]
  change (f.comp (C b*X)).rootMultiplicity z = _
  rw [order_comp hf (by simp [hb]),eval_mul,eval_C,eval_X]

theorem scaled_clock (hb : b ≠ 0) (h : Clock c D f S 1) (B : ℕ) :
    Clock c D (scaled b B f) (scaled b 1 S) 1 := by
  have hn : scaled b B f ≠ 0 := by
    intro hz
    have hx := Good.coeff_dilate b f f.natDegree
    have he := (mul_eq_zero.mp hz).resolve_left (C_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hb)))
    rw [he,coeff_zero,coeff_natDegree] at hx
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr h.nz) (pow_ne_zero _ hb) hx.symm
  refine ⟨h.pos,h.den,hn,one_ne_zero,?_⟩
  have he := congrArg (Good.dilate b) h.eqn
  simp only [map_sub,map_mul,map_natCast,map_one,one_mul] at he
  rw [scaled,scaled,derivative_C_mul,derivative_C_mul,Good.derivative_dilate,
    Good.derivative_dilate,pow_one,map_one]
  have hc : C b⁻¹ * C b = 1 := by rw [← map_mul,inv_mul_cancel₀ hb,map_one]
  linear_combination C (b^B)⁻¹*C b⁻¹*C b*he + C (b^B)⁻¹*Good.dilate b f*hc

theorem scaled_border (h : border P = f^r) (b : K) (B : ℕ) (t : K := 1) :
    border (dilate t b (b^(r*B))⁻¹ P) = scaled b B f ^ r := by
  rw [border_dilate,h,pow_comp,scaled,mul_pow,← map_pow,inv_pow,← pow_mul,Nat.mul_comm B]
  rfl

theorem Face.rescale_xy {t : K} (h : Face r s D c B P Q f J) (hb : b ≠ 0) (ht : t ≠ 0) :
    ∃ j, Face r s D c B (dilate t b (b^(r*B))⁻¹ P) (dilate t b (b^(s*B))⁻¹ Q)
      (scaled b B f) j := by
  obtain ⟨S,hS⟩ := h.clock
  let a := (b^(r*B))⁻¹
  let d := (b^(s*B))⁻¹
  refine ⟨_,h.left,h.right,h.coprime,h.dp,h.bound,scaled_monic hb h.degree h.monic,
    scaled_degree hb h.degree,⟨_,scaled_clock hb hS B⟩,scaled_border h.first b B t,
    scaled_border h.second b B t,?_,localJac_dilate h.equation t b a d⟩
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (inv_ne_zero (pow_ne_zero _ hb)) (inv_ne_zero (pow_ne_zero _ hb))) hb) h.jn)
    (pow_ne_zero _ ht)

theorem Face.rescale (h : Face r s D c B P Q f J) (hb : b ≠ 0) :
    ∃ j, Face r s D c B (dilate 1 b (b^(r*B))⁻¹ P) (dilate 1 b (b^(s*B))⁻¹ Q)
      (scaled b B f) j :=
  h.rescale_xy hb one_ne_zero

theorem Data.rescale (h : Data r s D c B γ P Q R f J) (hb : b ≠ 0) (hg : 0 < γ)
    (hm : 0 < B) :
    ∃ U V W : Plane K, ∃ j : K, Data r s D c B γ U V W (scaled b B f) j := by
  obtain ⟨j,hj⟩ := h.toFace.rescale hb
  let a := (b^(r*B))⁻¹
  let d := (b^(s*B))⁻¹
  obtain ⟨T,ht⟩ := Residue.table (scale_monic h.table.monic 1 hb)
    (Nat.mul_pos (Nat.zero_lt_of_lt h.left) hm) hg (h.table.first.dilate 1 b a)
    (n := s*B) (h.table.second.dilate 1 b d)
  exact ⟨_,_,_,_,hj.withTable ht⟩

end J2.Poles
