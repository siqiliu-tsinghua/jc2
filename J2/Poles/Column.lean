module

public import J2.Double.Focus
public import J2.Residue.Shifts

/-! # A common column for all roots of a crossing ending at the highest vertex -/

@[expose] public section
noncomputable section
namespace J2

variable {K : Type*} [Field K] {P Q H : Plane K} {z J : K}
  {r s g M B u D c k γ : ℕ}

open MvPolynomial in
theorem Branch.col_clock [CharZero K] (h : Branch P Q H z g r s M B u 1 D c k) :
    ∃ S : Polynomial K, Clock c D (col H) S 1 := by
  obtain ⟨p,_,hp,_,he,_⟩ := h.powers
  have hx := h.minimal.keller.aux h.leading_left
    (Nat.cast_pos.mpr (Nat.mul_pos h.degrees.left_pos h.edge.dp))
    (by rw [mixed_zero,mixed_one]; have := h.edge.up; omega)
  rw [he] at hx
  obtain ⟨G,hG,hj⟩ := hx.of_power h.base_ne hp h.degrees.left_pos
  refine ⟨col G,h.edge.cp,h.edge.dp,h.col_ne,one_ne_zero,?_⟩
  have hc : (c:ℤ) = -(1:ℕ)+(u:ℤ) := by have := h.edge.sum; have := h.edge.up; omega
  have ht := congrArg col (euler_cross h.homogeneous hG 1)
  simp only [flux,show (1:Fin 2) ≠ 0 by decide,ite_false,mixed_zero,mixed_one,hj,
    map_natCast,map_mul,map_sub,map_intCast,col_x,col_deriv,← hc,Int.cast_natCast] at ht
  rw [map_one,one_mul]
  push_cast at ht
  linear_combination -ht

namespace Poles
open Residue

structure Data (r s D c B γ : ℕ) (P Q R : Plane K) (f : Polynomial K) (J : K) : Prop where
  left : 1 < r
  right : r < s
  coprime : Nat.Coprime r s
  dp : 0 < D
  bound : c ≤ (r+s)*D
  monic : f.Monic
  degree : f.natDegree = B
  clock : ∃ S, Clock c D f S 1
  first : border P = f^r
  second : border Q = f^s
  jn : J ≠ 0
  equation : localJac (↑(r*D:ℕ)) (↑(s*D:ℕ)) P Q = MvPolynomial.C J*x K^((r+s)*D-c)
  table : Table P Q R (r*B) (s*B) γ

variable {f : Polynomial K} {R : Plane K} {a : K}

open Polynomial in
theorem scaled_order (hf : f ≠ 0) (ha : a ≠ 0) (z : K) :
    (f*C a).rootMultiplicity z = f.rootMultiplicity z := by
  rw [rootMultiplicity_mul (mul_ne_zero hf (C_ne_zero.mpr ha)),rootMultiplicity_C,add_zero]

open Polynomial in
theorem Clock_scaled (h : ∃ S, Clock c D f S 1) (ha : a ≠ 0) :
    ∃ S, Clock c D (f*C a) S 1 := by
  obtain ⟨S,hS⟩ := h
  refine ⟨S,hS.pos,hS.den,mul_ne_zero hS.nz (C_ne_zero.mpr ha),hS.source,?_⟩
  rw [derivative_mul,derivative_C]
  linear_combination C a*hS.eqn

open MvPolynomial in
theorem input_column [CharZero K] (h : Branch P Q H z g r s M B u 1 D c k)
    (hγ : γ = u+1) (he : D+g = B*γ) :
    ∃ U V R : Plane K, ∃ f : Polynomial K, ∃ J : K, Data r s D c B γ U V R f J ∧
      f.rootMultiplicity (z^u) = k ∧ f.rootMultiplicity 0 = (col H).rootMultiplicity 0 ∧
      f = col H*Polynomial.C (col H).leadingCoeff⁻¹ := by
  let U := reindex (mixed u 1) (↑(r*D:ℕ)) 1 P
  let V := reindex (mixed u 1) (↑(s*D:ℕ)) 1 Q
  obtain ⟨p,q,hp,hq,hf,hg⟩ := h.powers
  obtain ⟨J,hJ,hj⟩ := h.minimal.keller
  have hu := h.leading_left.bound
  have hv := h.leading_right.bound
  rw [Nat.cast_one] at hu hv hf hg
  have hU : Level (dir 1 γ) U (r*B) := by
    have ht := hu.column
    rw [h.degrees.left,← Nat.cast_add,show r*D+r*g = r*B*γ by rw [← mul_add,he,mul_assoc]] at ht
    unfold Level
    rw [dir_one,← Nat.cast_mul]
    simp only [hγ,Nat.cast_add,Nat.cast_one] at ht ⊢
    exact ht
  have hV : Level (dir 1 γ) V (s*B) := by
    have ht := hv.column
    rw [h.degrees.right,← Nat.cast_add,show s*D+s*g = s*B*γ by rw [← mul_add,he,mul_assoc]] at ht
    unfold Level
    rw [dir_one,← Nat.cast_mul]
    simp only [hγ,Nat.cast_add,Nat.cast_one] at ht ⊢
    exact ht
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
  have hγ' : 0 < γ := by omega
  have hU' := hU.C_mul b
  have hV' := hV.C_mul d
  have hw : MonicY (C b*U) (r*B) := by
    refine ⟨hU'.axis_of_level (by simpa using hγ'),?_⟩
    have hd' : (f^r).natDegree = r*B := by rw [Polynomial.natDegree_pow,h₁]
    change Bound (dir 1 γ) _ ((↑(r*B:ℕ))*(γ:ℤ)) at hU'
    rw [hU'.slice_corner,h₃,← hd',Polynomial.coeff_natDegree,(hm.pow r).leadingCoeff,map_one]
  obtain ⟨R,hr⟩ := table hw (Nat.mul_pos h.degrees.left_pos (by have := h.edge.height; omega))
    hγ' hU' hV'
  have h' := h.chart
  refine ⟨C b*U,C d*V,R,f,b*d*(-1*J),⟨h'.left,h'.right,h'.coprime,h'.dp,h'.bound,hm,h₁,
    Clock_scaled h.col_clock ha,h₃,h₄,mul_ne_zero (mul_ne_zero (div_ne_zero (pow_ne_zero _ ha) hp)
      (div_ne_zero (pow_ne_zero _ ha) hq)) (mul_ne_zero (by simp) hJ),?_,hr⟩,
    (scaled_order h.col_ne ha _).trans h.col_order,scaled_order h.col_ne ha _,rfl⟩
  rw [localJac_scale]
  unfold U V
  have hc : (c:ℤ) = (u:ℤ)-1 := by have := h.edge.up; have := h.edge.sum; omega
  rw [column_source hu hv hj,Int.cast_one,← hc,← Nat.cast_add,← add_mul,
    ← Nat.cast_sub h'.bound,Int.toNat_natCast,← mul_assoc,← map_mul]

open MvPolynomial in
theorem input [CharZero K] (h : Branch P Q H z g r s M B u 1 D c k)
    (hγ : γ = u+1) (he : D+g = B*γ) :
    ∃ U V R : Plane K, ∃ f : Polynomial K, ∃ J : K, Data r s D c B γ U V R f J ∧
      f.rootMultiplicity (z^u) = k ∧ f.rootMultiplicity 0 = (col H).rootMultiplicity 0 := by
  obtain ⟨U,V,R,f,J,hd,hk,h₀,_⟩ := input_column h hγ he
  exact ⟨U,V,R,f,J,hd,hk,h₀⟩

end Poles
end J2
