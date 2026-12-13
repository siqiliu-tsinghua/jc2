module

public import J2.Cover.Cyclic
public import J2.Cover.Input
public import J2.Poles.Face

/-! # A full crossing on the cover of arbitrary degree -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2
namespace Cover
open Residue Poles

variable {K : Type*} [Field K] {P Q H : Plane K} {z : K}
  {r s g M B u v D c k γ : ℕ}

theorem level (hγ : γ = u+v) (he : D+v*g = B*γ) (hp : P.totalDegree = r*g)
    (h : Bound (mixed u v) P (↑(r*D:ℕ))) :
    Level (dir 1 γ) (reindex (mixed u v) (↑(r*D:ℕ)) 1 P) (r*B) := by
  intro d hd
  obtain ⟨w,hw,rfl⟩ := reindex_hit hd
  have hh := degree_mem hw
  rw [degree_pair,hp] at hh
  have ht : v*w 0+v*w 1 ≤ v*(r*g) := by rw [← mul_add]; exact Nat.mul_le_mul_left _ hh
  have hs : r*D+v*(r*g) = r*B*γ := by rw [mul_left_comm v r,← mul_add,he,mul_assoc]
  rw [hγ] at hs
  rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (h _ hw)),wt_mixed,dir_one,
    mul_one,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul,
    hγ,Nat.mul_add (w 1),mul_comm (w 1) u,mul_comm (w 1) v]
  omega

theorem clock [CharZero K] (h : Branch P Q H z g r s M B u v D c k) :
    ∃ S : Polynomial K, Clock c D (col H) S 1 := by
  obtain ⟨p,_,hp,_,he,_⟩ := h.powers
  have hx := h.minimal.keller.aux h.leading_left
    (Nat.cast_pos.mpr (Nat.mul_pos h.degrees.left_pos h.edge.dp))
    (by rw [h.edge.cast_sum]; exact Int.natCast_nonneg c)
  rw [he] at hx
  obtain ⟨G,hG,hj⟩ := hx.of_power h.base_ne hp h.degrees.left_pos
  have ht := col_cross h.homogeneous hG
  rw [hj,h.edge.cast_sum,mixed_zero] at ht
  have hn : (v:K) ≠ 0 := Nat.cast_ne_zero.mpr h.edge.pos.ne'
  refine ⟨Polynomial.C (v:K)⁻¹*col G,h.edge.cp,h.edge.dp,h.col_ne,one_ne_zero,?_⟩
  rw [Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add,map_one]
  have hv : Polynomial.C (v:K)⁻¹*(v:Polynomial K) = 1 := by
    rw [← map_natCast (Polynomial.C : K →+* Polynomial K),← map_mul,inv_mul_cancel₀ hn,map_one]
  push_cast at ht
  linear_combination -Polynomial.C (v:K)⁻¹*ht + col H*hv

theorem original_bound {E : ℕ} (h : Bound (mixed u v) P E) (a : K) :
    Bound (inward u 1) (C a*reindex (mixed u v) E 1 P) (-(E:ℤ)) := by
  apply Bound.C_mul
  intro t ht
  obtain ⟨d,hd,rfl⟩ := reindex_hit ht
  have hh := h _ hd
  rw [wt_inward,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr hh),wt_mixed,
    one_mul]
  have : 0 ≤ (v:ℤ)*d 0 := by positivity
  omega

theorem face_coordinates [CharZero K] (h : Branch P Q H z g r s M B u v D c k) :
    ∃ b d J : K, b ≠ 0 ∧ d ≠ 0 ∧ Poles.Face r s D c B
      (C b*reindex (mixed u v) (↑(r*D:ℕ)) 1 P)
      (C d*reindex (mixed u v) (↑(s*D:ℕ)) 1 Q) (GD.unitLeading (col H)) J := by
  let U := reindex (mixed u v) (↑(r*D:ℕ)) 1 P
  let V := reindex (mixed u v) (↑(s*D:ℕ)) 1 Q
  obtain ⟨p,q,hp,hq,hf,hg⟩ := h.powers
  obtain ⟨J,hJ,hj⟩ := h.minimal.keller
  have hu := h.leading_left.bound
  have hv := h.leading_right.bound
  let a := (col H).leadingCoeff⁻¹
  let b := a^r/p
  let d := a^s/q
  let f := col H*Polynomial.C a
  have ha : a ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr h.col_ne)
  have hm : f.Monic := Polynomial.monic_mul_leadingCoeff_inv h.col_ne
  have h₁ : f.natDegree = B := by
    dsimp only [f]; rw [Polynomial.natDegree_mul_C ha,h.col_degree]
  have h₃ : border (C b*U) = f^r := by
    have ht : border U = Polynomial.C p*(col H)^r := by
      rw [hu.border_reindex,hf]
      change col _ = _
      rw [map_mul,map_pow,col_C]
    rw [map_mul,border_C,ht,← mul_assoc,← map_mul,show b*p = a^r from div_mul_cancel₀ _ hp,
      map_pow,mul_comm]
    exact (mul_pow _ _ _).symm
  have h₄ : border (C d*V) = f^s := by
    have ht : border V = Polynomial.C q*(col H)^s := by
      rw [hv.border_reindex,hg]
      change col _ = _
      rw [map_mul,map_pow,col_C]
    rw [map_mul,border_C,ht,← mul_assoc,← map_mul,show d*q = a^s from div_mul_cancel₀ _ hq,
      map_pow,mul_comm]
    exact (mul_pow _ _ _).symm
  have h' := h.chart
  have hb : b ≠ 0 := div_ne_zero (pow_ne_zero _ ha) hp
  have hd : d ≠ 0 := div_ne_zero (pow_ne_zero _ ha) hq
  refine ⟨b,d,b*d*(-(v:K)*J),hb,hd,h'.left,h'.right,h'.coprime,h'.dp,h'.bound,hm,h₁,
    Clock_scaled (clock h) ha,h₃,h₄,mul_ne_zero (mul_ne_zero hb hd)
        (mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr h.edge.pos.ne')) hJ),?_⟩
  rw [localJac_scale]
  have hc : (c:ℤ) = (u:ℤ)-v := by have := h.edge.sum; have := h.edge.slope; omega
  rw [column_source hu hv hj,Int.cast_natCast,← hc,← Nat.cast_add,← add_mul,
    ← Nat.cast_sub h'.bound,Int.toNat_natCast,← mul_assoc,← map_mul]

theorem full_coordinates [CharZero K] (h : Branch P Q H z g r s M B u v D c k)
    (hγ : γ = u+v) (he : D+v*g = B*γ) :
    ∃ (b d : K) (R : Plane K) (J : K), Poles.Data r s D c B γ
      (C b*reindex (mixed u v) (↑(r*D:ℕ)) 1 P)
      (C d*reindex (mixed u v) (↑(s*D:ℕ)) 1 Q) R (GD.unitLeading (col H)) J := by
  let U := reindex (mixed u v) (↑(r*D:ℕ)) 1 P
  let V := reindex (mixed u v) (↑(s*D:ℕ)) 1 Q
  obtain ⟨b,d,J,_,_,g⟩ := face_coordinates h
  have hU := level hγ he h.degrees.left h.leading_left.bound
  have hV := level hγ he h.degrees.right h.leading_right.bound
  let f := GD.unitLeading (col H)
  have hγ' : 0 < γ := by have := h.edge.up; omega
  have hU' := hU.C_mul b
  have hV' := hV.C_mul d
  have hw : MonicY (C b*U) (r*B) := by
    refine ⟨hU'.axis_of_level (by simpa using hγ'),?_⟩
    have hd' : (f^r).natDegree = r*B := by rw [Polynomial.natDegree_pow,g.degree]
    change Bound (dir 1 γ) _ ((↑(r*B:ℕ))*(γ:ℤ)) at hU'
    rw [hU'.slice_corner,g.first,← hd',Polynomial.coeff_natDegree,(g.monic.pow r).leadingCoeff,map_one]
  obtain ⟨R,hr⟩ := table hw (Nat.mul_pos h.degrees.left_pos (by have := h.edge.height; omega))
    hγ' hU' hV'
  exact ⟨b,d,R,J,g.withTable hr⟩

theorem full [CharZero K] (h : Branch P Q H z g r s M B u v D c k)
    (hγ : γ = u+v) (he : D+v*g = B*γ) :
    ∃ U V R : Plane K, ∃ J : K, Poles.Data r s D c B γ U V R (GD.unitLeading (col H)) J ∧
      Character u v (r*D) U ∧ Character u v (s*D) V := by
  obtain ⟨b,d,R,J,ht⟩ := full_coordinates h hγ he
  exact ⟨_,_,R,J,ht,from_mixed h.edge.pos h.leading_left.bound b,
    from_mixed h.edge.pos h.leading_right.bound d⟩

end Cover
end J2
