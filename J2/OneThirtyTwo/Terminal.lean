module

public import J2.OneThirtyTwo.Clock
public import J2.Poles.Leading

/-! # Local contribution at a simple root of the two-orbit column -/

@[expose] public section
noncomputable section
namespace J2

open Residue
variable {K : Type*} [Field K] {P Q U V : Plane K} {r s c k m n N i p : ℕ} {v : K}

theorem Residue.Value.swapped_power (h : Value Q (x K^n*P^p) m N i v) (hm : 0 < m)
    (path : Shifts r s c k P Q U V) : Value V (x K^n*U^p) m N i v := by
  induction path with
  | refl => exact h
  | push _ tie _ _ _ ih =>
    have ht := ih.shift hm tie.ap
    simpa only [map_mul,map_pow,subst_x] using ht _

namespace OneThirtyTwo
open Polynomial
variable [CharZero K] {J : K} {A B R : Polynomial K}

theorem square_value {a b d e l : K} (he : e ≠ 0)
    (h₁ : a*d = J) (h₂ : 4*a*e = 3*b*d) (h₃ : 2*a*b-v*e = d*l)
    (h₄ : b^2 = e*l) :
    3*v^2*e^3 = b^3*J := by
  have hr : 3*v*e = 2*a*b := by
    apply mul_left_cancel₀ he
    linear_combination -3*e*h₃ + b*h₂ + 3*d*h₄
  have ht : 4*a^2*e = 3*b*J := by linear_combination a*h₂+3*b*h₁
  linear_combination (1/3)*e*(3*v*e+2*a*b)*hr + (1/3)*b^2*ht

set_option maxHeartbeats 600000 in
theorem leading_square (ha : A.natDegree = 3) (hb : B.natDegree = 4)
    (hag : ∀ i, i ≠ 0 → i ≠ 3 → A.coeff i = 0)
    (hbg : ∀ i, i ≠ 1 → i ≠ 4 → B.coeff i = 0)
    (he : 3*A*derivative B-4*derivative A*B = C (3*J))
    (hd : R.degree < 4) (hr : R.coeff 3 = v*B.coeff 4) (hv : B ∣ A^2-R) :
    3*v^2*B.coeff 4^3 = A.coeff 3^3*J := by
  obtain ⟨L,hL⟩ := hv
  have hB : B ≠ 0 := by intro h; rw [h,natDegree_zero] at hb; contradiction
  have hn : B.coeff 4 ≠ 0 := by rw [← hb,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hB
  have hr' : R.natDegree ≤ 3 := by
    by_cases hz : R = 0
    · simp [hz]
    have hlt := (natDegree_lt_iff_degree_lt hz).mpr (show R.degree < ↑(4:ℕ) from hd)
    omega
  have hl : L.natDegree ≤ 2 := by
    by_cases h : L = 0
    · simp [h]
    have hh := natDegree_sub_le (A^2) R
    rw [hL,natDegree_mul hB h,hb,natDegree_pow,ha] at hh
    omega
  have hL' (i : ℕ) (hi : 2 < i) : L.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hR' (i : ℕ) (hi : 3 < i) : R.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [pow_two] at hL
  have ht := congrArg (fun p : Polynomial K => p.coeff 3) hL
  have hs := congrArg (fun p : Polynomial K => p.coeff 6) hL
  rw [mul_assoc,mul_assoc (4:Polynomial K)] at he
  have e₀ := congrArg (fun p : Polynomial K => p.coeff 0) he
  have e₃ := congrArg (fun p : Polynomial K => p.coeff 3) he
  norm_num [coeff_sub,coeff_ofNat_mul,coeff_C,coeff_product,coeff_derivative,Finset.sum_range_succ]
    at e₀ e₃ ht hs
  simp (disch := decide) only [hL',hR',hag,hbg,hr,mul_zero,zero_mul,add_zero,zero_add,sub_zero]
    at e₀ e₃ ht hs
  apply square_value (a := A.coeff 0) (d := B.coeff 1) (l := L.coeff 2) hn
  · linear_combination (1/3)*e₀
  · linear_combination (1/3)*e₃
  · linear_combination ht
  · linear_combination hs

theorem terminal [IsAlgClosed K] (h : Chart P Q 3 4 3 5 1)
    (hj : localJac 9 12 P Q = MvPolynomial.C J*x K^16)
    (hv : Value Q (x K^36*P^2) 4 128 44 v) :
    3*v^2*(border Q).coeff 4^3 = (border P).coeff 3^3*J := by
  obtain ⟨F,G,path,hc,t⟩ := h.forced (a := 8) (b := 3)
    (by decide +kernel) (by decide) (by decide)
  obtain ⟨B,W,hp,hb,hr⟩ := hv.swapped_power (by decide) path
  have hw := hp.zoom (by decide) hb t.ap t.bp t.second (by decide : 8*4+157 ≤ 3*128)
  have hq := t.first
  rw [← Nat.cast_mul] at hq
  rw [map_mul,map_pow,map_pow,show zoom 8 3 (x K) = x K^3 from subst_x _ _,zoom_eq hq,
    mul_pow,← pow_mul,← pow_mul,← mul_assoc,← pow_add] at hw
  have ha := hc.first.column_degree t.ap t.bp t.first
  have hb' := hc.second.column_degree t.ap t.bp t.second
  have he := congrArg border (inward_source t.first t.second (path.keep hj))
  rw [border_localJac] at he
  norm_num at hw ha hb' he hr
  obtain ⟨r,c,hc',_,hd,ht,hdv⟩ := hw.lead_coeff (by decide : 156 < 157) hb' (by
    intro hz; rw [hz,natDegree_zero] at hb'; contradiction)
    (by rw [mul_zero,sub_zero] : _-_*0 = x K^156*_)
  rw [map_pow] at hdv
  have h₃ := (t.first.initial_top t.bp).trans (by rw [path.border_eq.1])
  have h₄ := (t.second.initial_top t.bp).trans (by rw [path.border_eq.2])
  rw [initialCol] at h₃ h₄
  norm_num at h₃ h₄
  rw [← h₃,← h₄]
  apply leading_square ha hb' _ _ _ hd _ hdv
  · intro i h₀ h₃
    by_cases hi : 3 < i
    · exact coeff_eq_zero_of_natDegree_lt (ha ▸ hi)
    apply t.first.column_gap
    omega
  · intro i h₁ h₄
    by_cases hi : 4 < i
    · exact coeff_eq_zero_of_natDegree_lt (hb' ▸ hi)
    apply t.second.column_gap
    omega
  · rw [map_mul]
    linear_combination he
  · rw [ht,hc',show (156:ℕ) = 3*44+8*3 from rfl,entry_zoom 8 (by decide : 0 < 3),hr]

end OneThirtyTwo
end J2
