module

public import J2.Residue.Lead

/-!
# Uniqueness of a contribution and the quadratic change of parameter

Over the cover X = t² the involution (t,w) ↦ (-t,-w) exchanges
the two nonzero poles. Contributions at odd order agree. For odd
denominator degree both the denominator and numerator change sign
to keep the denominator monic.
-/

@[expose] public section
noncomputable section
namespace J2.Residue
open MvPolynomial

variable {K : Type*} [Field K] {P Q B D R S : Plane K} {m N i j : ℕ}

theorem Piece.unique (h : Piece P Q B R m N) (g : Piece P Q D S m N)
    (he : border B = border D) : x K^N ∣ R-S := by
  obtain ⟨V,H,Z,U,hc,hp,hq⟩ := h.data
  obtain ⟨W,L,T,Y,_,hP,hQ⟩ := g.data
  rw [he] at hc
  have hb : x K^N ∣ B-D := by
    apply low_cancel (h.monic.sub g.monic) g.monic hc (H := V-W)
    exact ⟨T-Z,by linear_combination hP - hp⟩
  obtain ⟨A,hA⟩ := hb
  have hv : x K^N ∣ V-W := by
    apply x_pow_cancel_left g.monic.border_ne
    exact ⟨T-Z-A*V,by linear_combination hP - hp - V*hA⟩
  obtain ⟨E,hE⟩ := hv
  apply low_cancel (h.low.sub g.low) g.monic hc (H := H-L)
  exact ⟨Y-U-H*A-S*E,by linear_combination hQ - hq - H*hA - S*hE⟩

def mirror : Plane K →ₐ[K] Plane K := subst (-x K) (-y K)

theorem mirror_entry (P : Plane K) (i j : ℕ) :
    entry (mirror P) i j = (-1:K)^(i+j)*entry P i j := by
  unfold entry
  conv_lhs => rw [P.as_sum,map_sum,coeff_sum]
  conv_rhs => rw [P.as_sum,coeff_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  have he : mirror (monomial d (P.coeff d)) =
      monomial d ((-1:K)^(d 0+d 1)*P.coeff d) := by
    rw [monomial_pair,monomial_pair,mirror,map_mul,map_mul,map_pow,map_pow,subst_C,
      subst_x,subst_y,map_mul,map_pow,map_neg,map_one C,pow_add,neg_pow,neg_pow]
    ring
  rw [he,coeff_monomial,coeff_monomial]
  split
  · subst d; simp
  · simp

theorem mirror_border (P : Plane K) :
    border (mirror P) = (border P).comp (-Polynomial.X) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [mirror]
  | add p q h k => rw [map_add,map_add,h,k,map_add,Polynomial.add_comp]
  | mul_X p t ih =>
    rw [map_mul,map_mul,ih,map_mul,Polynomial.mul_comp]
    have hh : t = 0 ∨ t = 1 := by omega
    rcases hh with rfl|rfl
    · change _*border (mirror (x K)) = _*(border (x K)).comp _
      simp [mirror]
    · change _*border (mirror (y K)) = _*(border (y K)).comp _
      simp [mirror]

theorem mirror_bound {a : ℤ} (h : Bound (axis 1) P a) : Bound (axis 1) (mirror P) a :=
  h.subst (by simpa using (bound_x K (axis 1)).C_mul (-1))
    (by simpa using (bound_y K (axis 1)).C_mul (-1))

def reflect (m : ℕ) (P : Plane K) := C ((-1:K)^m)*mirror P

theorem reflect_mul (P Q : Plane K) (m : ℕ) :
    reflect m P * reflect m Q = mirror (P*Q) := by
  rw [reflect,reflect,map_mul,mul_mul_mul_comm,← map_mul,← mul_pow,neg_mul_neg,one_mul,
    one_pow,map_one,one_mul]

theorem reflect_entry (P : Plane K) (m i j : ℕ) :
    entry (reflect m P) i j = (-1:K)^(m+(i+j))*entry P i j := by
  rw [reflect,entry_scale,mirror_entry,← mul_assoc,← pow_add]

theorem reflect_monic (h : MonicY P m) : MonicY (reflect m P) m := by
  refine ⟨(mirror_bound h.bound).C_mul _,?_⟩
  ext i
  rw [slice_coeff,reflect_entry,← slice_coeff,h.top]
  cases i with
  | zero => simp [(show Even (m+m) from ⟨m,rfl⟩).neg_one_pow]
  | succ n => rw [Polynomial.coeff_one,ite_eq_right (by omega),mul_zero]

theorem Piece.reflect (h : Piece P Q B R m N) (hn : Even N) :
    Piece (mirror P) (mirror Q) (Residue.reflect m B) (Residue.reflect m R) m N := by
  obtain ⟨V,H,Z,U,hc,hp,hq⟩ := h.data
  refine ⟨reflect_monic h.monic,(mirror_bound h.low).C_mul _,
    Residue.reflect m V,Residue.reflect m H,mirror Z,mirror U,?_,?_,?_⟩
  · obtain ⟨a,b,he⟩ := (show IsCoprime (border (mirror B)) (border (mirror V)) by
      rw [mirror_border,mirror_border]
      exact hc.map (Polynomial.compRingHom _))
    let d := Polynomial.C ((-1:K)^m)
    have hd : d*d = 1 := by
      unfold d
      rw [← map_mul,← mul_pow,neg_mul_neg,one_mul,one_pow,map_one]
    refine ⟨d*a,d*b,?_⟩
    rw [Residue.reflect,Residue.reflect,map_mul,map_mul,border_C,
      show Polynomial.C ((-1:K)^m) = d from rfl,mul_mul_mul_comm d a,
      mul_mul_mul_comm d b,hd,one_mul,one_mul,he]
  · rw [reflect_mul]
    simp [hp,mirror,hn.neg_pow]
  · rw [reflect_mul,reflect_mul]
    simp [hq,mirror,hn.neg_pow]

theorem mirror_zoom (P : Plane K) : mirror (zoom 1 2 P) = zoom 1 2 P := by
  simp [mirror,zoom,subst_subst]

theorem mirror_half (h : Bound (inward 1 2) P (-(m:ℤ))) (hm : Even m) :
    mirror (reindex (inward 1 2) (-(m:ℤ)) 1 P) = reindex (inward 1 2) (-(m:ℤ)) 1 P := by
  have hh := mirror_zoom P
  rw [zoom_eq (a := 1) (b := 2) h,map_mul,map_pow,show mirror (x K) = -x K from subst_x _ _,
    hm.neg_pow] at hh
  exact mul_left_cancel₀ (pow_ne_zero m (X_ne_zero 0 : x K ≠ 0)) hh

theorem Piece.border_scalar (h : Piece P Q B R m N)
    (hd : (border P).natDegree = m) (hp : border P ≠ 0) (hn : 0 < N) :
    ∃ c : K, c ≠ 0 ∧ border P = border B*Polynomial.C c := by
  obtain ⟨V,_,Z,_,_,he,_⟩ := h.data
  have hb := border_of_pad he hn
  rw [map_mul] at hb
  have hv : border V ≠ 0 := right_ne_zero_of_mul (hb ▸ hp)
  rw [hb,Polynomial.natDegree_mul h.monic.border_ne hv,h.monic.border_degree] at hd
  obtain ⟨c,hc⟩ := Polynomial.natDegree_eq_zero.mp (show (border V).natDegree = 0 by omega)
  exact ⟨c,fun h₀ => hv (by rw [← hc,h₀,map_zero]),by rw [hc,hb]⟩

end J2.Residue

namespace J2.Residue
open Polynomial
variable {K : Type*} [Field K] [CharZero K] {P Q B R : Plane K} {m N i : ℕ} {z : K}

omit [CharZero K] in
theorem mirror_power (z : K) (m : ℕ) :
    ((X-C z)^m).comp (-X) = C ((-1:K)^m)*(X-C (-z))^m := by
  rw [pow_comp,sub_comp,X_comp,C_comp,map_neg,show -X-C z = -(X- -C z) by ring,
    neg_pow,map_pow,map_neg,map_one]

theorem Piece.mirror_value (h : Piece P Q B R (m+m) N) (hm : 0 < m)
    (hd : (border P).natDegree = m+m) (hp : Residue.mirror P = P) (hq : Residue.mirror Q = Q)
    (hz : z ≠ 0) (ho : (border P).rootMultiplicity z = m)
    (hn : Even N) (hi : i < N) (ht : Odd i) :
    ∃ U W, Piece P Q U W m N ∧ border U = (X-C z)^m ∧ entry R i (m+m-1) = 2*entry W i (m-1) := by
  have hPn : border P ≠ 0 := by intro hh; rw [hh,natDegree_zero] at hd; omega
  obtain ⟨c,hc,hB⟩ := h.border_scalar hd hPn (by omega)
  have hP : (border P).comp (-X) = border P := by rw [← mirror_border,hp]
  rw [hB,rootMultiplicity_mul (mul_ne_zero h.monic.border_ne (C_ne_zero.mpr hc)),
    rootMultiplicity_C,add_zero] at ho
  rw [hB,mul_comp,C_comp] at hP
  have hB' := mul_right_cancel₀ (C_ne_zero.mpr hc) hP
  have hdv := pow_rootMultiplicity_dvd (border B) z
  rw [ho] at hdv
  have hdv' : (X-C (-z))^m ∣ border B := by
    obtain ⟨L,hL⟩ := hdv
    exact ⟨C ((-1:K)^m)*L.comp (-X),by rw [← hB',hL,mul_comp,mirror_power]; ring⟩
  have hcop : IsCoprime ((X-C z)^m) ((X-C (-z))^m) := by
    apply IsCoprime.pow
    apply coprime_linear
    rw [eval_sub,eval_X,eval_C,sub_neg_eq_add,← two_mul]
    exact mul_ne_zero (by norm_num) hz
  have h₁ := (monic_X_sub_C z).pow m
  have h₂ := (monic_X_sub_C (-z)).pow m
  have hfac := eq_of_monic_of_dvd_of_natDegree_le (h₁.mul h₂) h.monic.border_monic
    (hcop.mul_dvd hdv hdv') (by rw [h.monic.border_degree,natDegree_mul h₁.ne_zero h₂.ne_zero]; simp)
  obtain ⟨U,V,W,T,hU,hV,hu,hv,hs⟩ := h.split hm hm h₁ (by simp) h₂ (by simp) hfac hcop hi
  have hU' := hU.reflect hn
  rw [hp,hq] at hU'
  have hu' : border (Residue.reflect m U) = border V := by
    rw [Residue.reflect,map_mul,border_C,mirror_border,hu,hv,mirror_power,← mul_assoc,← map_mul,
      ← mul_pow,neg_mul_neg,one_mul,one_pow,map_one,one_mul]
  have hx := x_dvd_entry (hU'.unique hV hu') hi (m-1)
  have he : Even (m+(i+(m-1))) := by
    obtain ⟨n,rfl⟩ := ht
    exact ⟨m+n,by omega⟩
  rw [entry_sub,reflect_entry,he.neg_one_pow,one_mul,sub_eq_zero] at hx
  rw [← hx,← two_mul (entry W i (m-1))] at hs
  exact ⟨U,W,hU,hu,hs⟩

theorem Piece.mirror_split (h : Piece P Q B R (m+m) N) (hm : 0 < m)
    (hd : (border P).natDegree = m+m) (hp : Residue.mirror P = P) (hq : Residue.mirror Q = Q)
    (hz : z ≠ 0) (ho : (border P).rootMultiplicity z = m)
    (hn : Even N) (hi : i < N) (ht : Odd i)
    (hr : entry R i (m+m-1) = 0) :
    ∃ U W, Piece P Q U W m N ∧ border U = (X-C z)^m ∧ entry W i (m-1) = 0 := by
  obtain ⟨U,W,hU,hu,hs⟩ := h.mirror_value hm hd hp hq hz ho hn hi ht
  rw [hr] at hs
  exact ⟨U,W,hU,hu,(mul_eq_zero.mp hs.symm).resolve_left (by norm_num)⟩

end J2.Residue
