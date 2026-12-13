module

public import J2.Cover.Axis
public import J2.GD.Positive.Column

/-! # Normalized data on a full cyclic cover -/

@[expose] public section
noncomputable section
namespace J2.Cover
open Residue

variable {K : Type*} [Field K] {P Q H : Plane K} {f : Polynomial K} {z J a : K}
  {g r s M B u v c k : ℕ}

open Polynomial in
theorem Data.chart (h : Data r s B c v P Q f J) (hz : f.rootMultiplicity z = k)
    (hk : B < c*k) (h₁ : 1 < r) (h₂ : r < s) (hc : Nat.Coprime r s) (hp : 0 < B)
    (hb : c ≤ (r+s)*B) : Chart (center z P) (center z Q) r s B c k := by
  have hn := mt (comp_X_add_C_eq_zero_iff (t := z)).mp h.monic.ne_zero
  have he : (f.comp (X+C z)).rootMultiplicity 0 = k := by
    rw [rootMultiplicity_eq_natTrailingDegree,map_zero,add_zero,comp_X,← rootMultiplicity_eq_natTrailingDegree,hz]
  refine ⟨h₁,h₂,hc,hp,hk,hb,Double.Column.starts ?_ hn he,Double.Column.starts ?_ hn he,J,h.axis.jn,?_⟩
  · rw [border_center,h.axis.first,pow_comp]
  · rw [border_center,h.axis.second,pow_comp]
  · rw [center,localJac_subst_y,h.axis.equation]; simp [y]

open MvPolynomial in
theorem input_keep [CharZero K] [IsAlgClosed K] (h : Branch P Q H z g r s M B u v B c k)
    (hu : u ≡ 1 [MOD v]) (he : B+v*g = B*(u+v)) (hk : k < B) (hc : 1 < c)
    (hd : ∀ l : ℤ, (↑(r*B:ℕ):ℤ) ∣ (↑(s*B:ℕ):ℤ)*l →
      (↑(r*B:ℕ):ℤ) ∣ (c:ℤ)*l → (↑(r*B:ℕ):ℤ) ∣ l)
    {R : Plane K → Plane K → Prop}
    (hR : ∀ b d : K, R (C b*reindex (mixed u v) (↑(r*B:ℕ)) 1 P)
      (C d*reindex (mixed u v) (↑(s*B:ℕ)) 1 Q))
    (step : ∀ (F G : Plane K) (l : ℕ) (w : K), 2 ≤ l → R F G → (w = 0 ∨ l ≡ 1 [MOD v]) →
      R (subst (x K) (shiftY l w) F) (subst (x K) (shiftY l w) G)) :
    ∃ (U V : Plane K) (J : K), Data r s B c v U V (GD.unitLeading (col H)) J ∧ R U V := by
  obtain ⟨t,_,ho⟩ := h.col_lift
  let U := reindex (mixed u v) (↑(r*B:ℕ)) 1 P
  let V := reindex (mixed u v) (↑(s*B:ℕ)) 1 Q
  obtain ⟨p,q,hp,hq,hf,hg⟩ := h.powers
  obtain ⟨J,hJ,hj⟩ := h.minimal.keller
  have hU := h.leading_left.bound
  have hV := h.leading_right.bound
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
      rw [hU.border_reindex,hf]
      change col _ = _
      rw [map_mul,map_pow,col_C]
    rw [map_mul,border_C,ht,← mul_assoc,← map_mul,show b*p = a^r from div_mul_cancel₀ _ hp,
      map_pow,mul_comm]
    exact (mul_pow _ _ _).symm
  have h₄ : border (C d*V) = f^s := by
    have ht : border V = Polynomial.C q*(col H)^s := by
      rw [hV.border_reindex,hg]
      change col _ = _
      rw [map_mul,map_pow,col_C]
    rw [map_mul,border_C,ht,← mul_assoc,← map_mul,show d*q = a^s from div_mul_cancel₀ _ hq,
      map_pow,mul_comm]
    exact (mul_pow _ _ _).symm
  have h₅ : f.rootMultiplicity t = k := (Poles.scaled_order h.col_ne ha _).trans ho
  have hh := h.chart
  have hv := h.edge.pos
  have hs : AxisData (r*B) (s*B) c ((r+s)*B-c) (C b*U) (C d*V) (f^r) (f^s)
      (b*d*(-((v:ℤ):K)*J)) := by
    refine ⟨h₃,h₄,pow_ne_zero _ hm.ne_zero,pow_ne_zero _ hm.ne_zero,
      Nat.mul_pos h.degrees.left_pos h.edge.dp,by rw [Polynomial.natDegree_pow,h₁],?_,
      by omega,by have := hh.bound; rw [add_mul] at *; omega,hd,
      mul_ne_zero (mul_ne_zero (div_ne_zero (pow_ne_zero _ ha) hp)
        (div_ne_zero (pow_ne_zero _ ha) hq))
        (mul_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr (by omega))) hJ),?_⟩
    · simpa using scaled_pow_mixed (r := r) (z := t) hm.ne_zero (one_ne_zero : (1:K) ≠ 0)
        h.degrees.left_pos (h₅.symm ▸ hh.kp) (by rw [h₁,h₅]; exact hk)
    · rw [localJac_scale]
      unfold U V
      have hc' : (c:ℤ) = (u:ℤ)-v := by have := h.edge.up; have := h.edge.sum; omega
      rw [column_source hU hV hj,← hc',← Nat.cast_add,← add_mul,
        ← Nat.cast_sub hh.bound,Int.toNat_natCast,← mul_assoc,← map_mul]
  have ht' := high he h.degrees.left hU
  obtain ⟨P',Q',h',⟨h₆,h₇,hr⟩,h₈,h₉⟩ := hs.lower_keep (l := u+v)
    (R := fun F G => Congruent F v (r*B) ∧ Congruent G v (s*B) ∧ R F G)
    (by omega) (ht'.C_mul b) ⟨scaled (parity hu hU) b,scaled (parity hu hV) d,hR b d⟩ (by
      intro F G l w hl hi hw
      have hw' := hi.1.pure_shift hw hs.mp
      exact ⟨hi.1.shift hw',hi.2.1.shift hw',step F G l w hl hi.2.2 hw'⟩)
  exact ⟨P',Q',_,⟨h',hm,h₁,h₆,h₇,h₈,h₉⟩,hr⟩

open MvPolynomial in
theorem input [CharZero K] [IsAlgClosed K] (h : Branch P Q H z g r s M B u v B c k)
    (hu : u ≡ 1 [MOD v]) (he : B+v*g = B*(u+v)) (hk : k < B) (hc : 1 < c)
    (hd : ∀ l : ℤ, (↑(r*B:ℕ):ℤ) ∣ (↑(s*B:ℕ):ℤ)*l →
      (↑(r*B:ℕ):ℤ) ∣ (c:ℤ)*l → (↑(r*B:ℕ):ℤ) ∣ l) :
    ∃ (U V : Plane K) (J : K), Data r s B c v U V (GD.unitLeading (col H)) J := by
  obtain ⟨U,V,J,h',_⟩ := input_keep h hu he hk hc hd (R := fun _ _ => True)
    (fun _ _ => trivial) (by intros; trivial)
  exact ⟨U,V,J,h'⟩

end J2.Cover
