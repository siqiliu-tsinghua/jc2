module

public import J2.Residue.Reverse

/-! # Recovering the first contributing row by ordinary polynomial division -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q B R D L : Plane K} {a b i j m N : ℕ}

theorem x_pow_cancel (hp : border P ≠ 0) (hd : x K^i ∣ P*Q) : x K^i ∣ Q := by
  induction i generalizing Q with
  | zero => simp
  | succ i ih =>
    obtain ⟨V,hv⟩ := hd
    rw [pow_succ',mul_assoc] at hv
    have he := congrArg border hv
    rw [map_mul,map_mul,border_x,zero_mul] at he
    obtain ⟨U,rfl⟩ := x_dvd ((mul_eq_zero.mp he).resolve_left hp)
    rw [mul_left_comm] at hv
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih ⟨V,mul_left_cancel₀ (X_ne_zero 0 : x K ≠ 0) hv⟩)

theorem x_pow_cancel_left (hp : border P ≠ 0) (hd : x K^i ∣ Q*P) : x K^i ∣ Q :=
  x_pow_cancel hp (by rwa [mul_comm])

theorem border_of_pad {T : Plane K} (h : P = Q+x K^i*T) (hi : 0 < i) :
    border P = border Q := by rw [h,map_add,map_mul,map_pow,border_x,zero_pow hi.ne',zero_mul,add_zero]

namespace Residue

theorem entry_zoom_zero (P : Plane K) (hb : 0 < b) (hh : ¬i ≡ a*j [MOD b]) :
    entry (zoom a b P) i j = 0 := by
  rw [← slice_coeff,slice_zoom]
  rcases lt_or_ge i (a*j) with hi|hi
  · exact Polynomial.X_pow_dvd_iff.mp (dvd_mul_right _ _) _ hi
  have hd : ¬b ∣ i-a*j := fun h => hh ((Nat.modEq_iff_dvd' hi).mpr h).symm
  conv_lhs => arg 2; rw [← Nat.sub_add_cancel hi]
  rw [Polynomial.coeff_X_pow_mul,Polynomial.coeff_expand hb,ite_eq_right hd]

theorem Piece.lead_coeff (h : Piece P Q B R m N) (hi : i < N)
    (hd : (border P).natDegree = m) (hp : border P ≠ 0)
    (he : Q-P*L = x K^i*D) :
    ∃ (r : Polynomial K) (v : K), v = (border P).coeff m ∧ v ≠ 0 ∧ r.degree < m ∧
      (∀ j, r.coeff j = entry R i j*v) ∧ border P ∣ border D-r := by
  obtain ⟨V,H,Z,T,hc,h₁,h₂⟩ := h.data
  have hb := border_of_pad h₁ (by omega)
  rw [map_mul] at hb
  have hv : border V ≠ 0 := right_ne_zero_of_mul (hb ▸ hp)
  rw [hb,Polynomial.natDegree_mul h.monic.border_ne hv,h.monic.border_degree] at hd
  have hv' := Polynomial.eq_C_of_natDegree_eq_zero (show (border V).natDegree = 0 by omega)
  let v := (border V).coeff 0
  have hv₀ : v ≠ 0 := fun hz => hv (hv'.trans ((congrArg Polynomial.C hz).trans (map_zero _)))
  have hx : x K^i*x K^(N-i) = x K^N := by rw [← pow_add,Nat.add_sub_cancel' hi.le]
  have h₃ : R*V+(H-V*L)*B = x K^i*(D-x K^(N-i)*(T-Z*L)) := by
    rw [h₁,h₂] at he
    linear_combination he + (T-Z*L)*hx
  obtain ⟨A,hA⟩ := low_cancel h.low h.monic hc (show x K^i ∣ R*V+(H-V*L)*B from ⟨_,h₃⟩)
  rw [hA] at h₃
  have h₄ : (H-V*L)*B = x K^i*(D-x K^(N-i)*(T-Z*L)-A*V) := by linear_combination h₃
  obtain ⟨U,hU⟩ := x_pow_cancel_left h.monic.border_ne (show x K^i ∣ (H-V*L)*B from ⟨_,h₄⟩)
  rw [hU,mul_assoc] at h₄
  have h₅ := congrArg border (mul_left_cancel₀ (pow_ne_zero i (X_ne_zero 0 : x K ≠ 0)) h₄)
  rw [map_mul,map_sub,map_sub,map_mul,map_pow,border_x,zero_pow (by omega : N-i ≠ 0),
    zero_mul,sub_zero,map_mul,hv'] at h₅
  have hr := h.low
  rw [hA] at hr
  refine ⟨border A*Polynomial.C v,v,?_,hv₀,?_,?_,?_⟩
  · rw [hb,hv',Polynomial.coeff_mul_C,← h.monic.border_degree,Polynomial.coeff_natDegree,
      h.monic.border_monic,one_mul]
  · rw [Polynomial.degree_mul_C hv₀]; exact low_border (low_of_pad hr)
  · intro j
    have hx' := Polynomial.coeff_X_pow_mul (slice A j) i 0
    rw [zero_add] at hx'
    rw [Polynomial.coeff_mul_C,hA,← slice_coeff,slice_x_pow_mul,hx',
      Polynomial.coeff_zero_eq_eval_zero,slice_border]
  · change border P ∣ border D-border A*Polynomial.C ((border V).coeff 0)
    rw [← h₅,hb,hv']
    exact ⟨Polynomial.C (v⁻¹)*border U,by
      change _ = border B*Polynomial.C v*_
      rw [mul_assoc,← mul_assoc (Polynomial.C v),← map_mul Polynomial.C,mul_inv_cancel₀ hv₀,map_one,one_mul,mul_comm]⟩

theorem Piece.lead (h : Piece P Q B R m N) (hi : i < N)
    (hd : (border P).natDegree = m) (hp : border P ≠ 0)
    (he : Q-P*L = x K^i*D) :
    ∃ (r : Polynomial K) (v : K), v ≠ 0 ∧ r.degree < m ∧
      (∀ j, r.coeff j = entry R i j*v) ∧ border P ∣ border D-r := by
  obtain ⟨r,v,_,hv,hr,hv',hd'⟩ := h.lead_coeff hi hd hp he
  exact ⟨r,v,hv,hr,hv',hd'⟩

end Residue
end J2
