module

public import J2.Cover.Full
public import J2.Path.Positive

/-! # Normalized coordinates and a common source for all centres of a positive side -/

@[expose] public section
noncomputable section
namespace J2.PositiveSide
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q H : Plane K}
    {r s g M B m n u v l D c : ℕ} {α : K}

theorem scale_column (hp : Bound (mixed u v) P (↑(r*D:ℕ))) (hα : α ≠ 0)
    (hs : face (mixed u v) (↑(r*D:ℕ)) P = C α*H^r) (hn : col H ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ border (C a*reindex (mixed u v) (↑(r*D:ℕ)) 1 P) =
      GD.unitLeading (col H)^r := by
  let b := (col H).leadingCoeff⁻¹
  have hb : b ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hn)
  refine ⟨b^r/α,div_ne_zero (pow_ne_zero _ hb) hα,?_⟩
  rw [map_mul,border_C,hp.border_reindex,hs]
  change _ * col _ = _
  rw [map_mul,col_C,map_pow,← mul_assoc,← map_mul,div_mul_cancel₀ _ hα,map_pow,mul_comm]
  exact (mul_pow _ _ _).symm

variable [CharZero K]

/-- The column clock on an intermediate mixed edge, before any choice
of the centre at which the next local chart will be taken. -/
theorem column_clock (h : PositiveSide P Q H r s g M B m n u v l D c) :
    ∃ S : Polynomial K, Clock c D (GD.unitLeading (col H)) S 1 := by
  obtain ⟨p,_,hp,_,he,_⟩ := h.powers
  have hc : (u:ℤ)-v = c := by rw [h.source,Nat.cast_sub h.slope.le]
  have hx := h.minimal.keller.aux h.first
    (Nat.cast_pos.mpr (Nat.mul_pos h.degrees.left_pos h.dp))
    (by rw [mixed_zero,mixed_one]; omega)
  rw [he] at hx
  obtain ⟨G,hG,hj⟩ := hx.of_power h.nz hp h.degrees.left_pos
  have ht := col_cross h.homogeneous hG
  rw [hj,mixed_one,mixed_zero] at ht
  have hn : (v:K) ≠ 0 := Nat.cast_ne_zero.mpr h.vp'.ne'
  refine ⟨Polynomial.C (v:K)⁻¹*col G,GD.unit_clock
    ⟨by rw [h.source]; exact Nat.sub_pos_of_lt h.slope,h.dp,h.col_ne,one_ne_zero,?_⟩⟩
  rw [Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add,map_one]
  have hv : Polynomial.C (v:K)⁻¹*(v:Polynomial K) = 1 := by
    rw [← map_natCast (Polynomial.C : K →+* Polynomial K),← map_mul,inv_mul_cancel₀ hn,map_one]
  rw [show -(v:ℤ)+u = c by omega] at ht
  push_cast at ht
  linear_combination -Polynomial.C (v:K)⁻¹*ht + col H*hv

theorem coordinates (h : PositiveSide P Q H r s g M B m n u v l D c) :
    ∃ b d J : K, b ≠ 0 ∧ d ≠ 0 ∧ Poles.Face r s D c B
      (C b*reindex (mixed u v) (↑(r*D:ℕ)) 1 P)
      (C d*reindex (mixed u v) (↑(s*D:ℕ)) 1 Q) (GD.unitLeading (col H)) J := by
  obtain ⟨p,q,hp,hq,hf,hg⟩ := h.powers
  obtain ⟨J,hJ,hj⟩ := h.minimal.keller
  obtain ⟨b,hb,h₁⟩ := scale_column h.first.bound hp hf h.col_ne
  obtain ⟨d,hd,h₂⟩ := scale_column h.second.bound hq hg h.col_ne
  refine ⟨b,d,b*d*(-(v:K)*J),hb,hd,h.degrees.one_lt,h.degrees.lt,h.degrees.coprime,h.dp,
    h.strict.le,GD.unit_monic h.col_ne,(GD.unit_degree h.col_ne).trans h.col_degree,
    h.column_clock,h₁,h₂,mul_ne_zero (mul_ne_zero hb hd)
        (mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr h.vp'.ne')) hJ),?_⟩
  have hc : (u:ℤ)-v = c := by rw [h.source,Nat.cast_sub h.slope.le]
  rw [localJac_scale,column_source h.first.bound h.second.bound hj,Int.cast_natCast,hc,
    ← Nat.cast_add,← add_mul,← Nat.cast_sub h.strict.le,Int.toNat_natCast,← mul_assoc,← map_mul]

end J2.PositiveSide
