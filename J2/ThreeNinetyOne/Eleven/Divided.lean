module

public import J2.ThreeNinetyOne.Eleven.Coupled

/-! # Integral representatives for the two response columns -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD

variable {K : Type*} [Field K]
    {P Q R H U V W A B : Plane K} {β J δ z a b c d u v : K}
    {f g h r l t p q : Polynomial K} {n i j m k e : ℕ}

variable {s w T M : K[X]} {α γ ρ ξ : K}

/-- Keep the divided derivative as a separate polynomial. This retains its
information under reduction even when the characteristic divides m. -/
structure Response (m e k : ℕ) (h r s T : K[X]) (J : K) : Prop where
  dr : r.natDegree ≤ k
  ds : s.natDegree ≤ k
  deriv : GD.radial r = (m:K[X])*s
  low : Agree e (C (h.coeff 0 ^ m)*r) (C (r.coeff 0)*h^m)
  equation : Agree (e+12) (h*s-GD.radial h*r) (C J*X^e*T)

def secondDrive (h : K[X]) (u v z : K) :=
  drive₂ h (drift 6 1 u v h) u v z

def thirdDrive (h : K[X]) (u v z : K) :=
  drive₃ h (drift 6 1 u v h) u v z

theorem reassemble (h w : K[X]) (c : K) (e m : ℕ) :
    let r := C c*h^m+X^e*w
    h*GD.radial r-GD.radial h*((m:K[X])*r) = X^e*shifted m e h w := by
  have hp (k : ℕ) (t : K[X]) :
      t*GD.radial (t^k) = (k:K[X])*GD.radial t*t^k := by
    cases k with
    | zero => simp [GD.radial]
    | succ k =>
      rw [GD.radial,derivative_pow,Nat.add_sub_cancel,GD.radial,pow_succ,map_natCast]
      ring
  have hq : GD.radial ((X:K[X])^e) = (e:K[X])*X^e := by
    apply mul_left_cancel₀ (X_ne_zero (R:=K))
    rw [hp,GD.radial,derivative_X,mul_one]
    ring
  have hz := hp m h
  simp only [shifted,GD.radial,derivative_add,derivative_mul,derivative_C] at hq hz ⊢
  linear_combination C c*hz + h*w*hq

variable [CharZero K]

theorem response_of_tail (hm : 0 < m) (he : 0 < e) (hek : e ≤ k)
    (hw : ∀ i, k < e+i → w.coeff i = -c*(h^m).coeff (e+i))
    (ht : Agree 12 (shifted m e h w) ((m:K[X])*C J*T)) :
    ∃ r s, Response m e k h r s T J := by
  let r := C c*h^m+X^e*w
  have hr : r.natDegree ≤ k := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    have hh := hw (i-e) (by omega)
    rw [Nat.add_sub_of_le (by omega : e ≤ i)] at hh
    unfold r
    rw [coeff_add,coeff_C_mul,coeff_X_pow_mul',ite_eq_left (by omega),hh]
    ring
  have hn : (m:K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let s := C (m:K)⁻¹ * GD.radial r
  have hs : GD.radial r = (m:K[X])*s := by
    unfold s
    rw [← C_eq_natCast,← mul_assoc,← map_mul,mul_inv_cancel₀ hn,map_one,one_mul]
  refine ⟨r,s,hr,(natDegree_C_mul_le _ _).trans ((GD.radial_le r).trans hr),hs,?_,?_⟩
  · have hg : Agree e r (C c*h^m) := by
      unfold Agree r
      rw [add_sub_cancel_left]; exact dvd_mul_right _ _
    have hh := hg.coeff he
    rw [coeff_C_mul,coeff_zero_eq_eval_zero (p:=h^m),eval_pow,← coeff_zero_eq_eval_zero] at hh
    rw [hh,map_mul,mul_comm (C c),mul_assoc (C (h.coeff 0 ^ m))]
    exact (Agree.refl _).mul hg
  have h₁ : (m:K[X])*(h*s-GD.radial h*r) = X^e*shifted m e h w := by
    rw [← show h*GD.radial r-GD.radial h*((m:K[X])*r) = X^e*shifted m e h w from
      reassemble h w c e m,hs]
    ring
  obtain ⟨p,hp⟩ := ht
  refine ⟨C (m:K)⁻¹*p,?_⟩
  apply mul_left_cancel₀ (show (m:K[X]) ≠ 0 from Nat.cast_ne_zero.mpr hm.ne')
  rw [mul_sub,h₁,pow_add]
  have hv : (m:K[X])*C (m:K)⁻¹ = 1 := by
    rw [← C_eq_natCast,← map_mul,mul_inv_cancel₀ hn,map_one]
  linear_combination X^e*hp-X^e*X^12*p*hv

theorem Coupled.second {d₁ : K[X]} (a : Coupled f g h d₁ w l β z J u v c d) :
    ∃ r s, Response 7 37 38 h r s (secondDrive h u v z) J := by
  refine response_of_tail (c:=c) (w:=w) (by decide) (by decide) (by decide)
    (fun i hi => a.seventh i (by omega)) ?_
  rw [secondDrive,← a.change]
  exact a.two

theorem Coupled.third {d₁ : K[X]} (a : Coupled f g h d₁ w l β z J u v c d) :
    ∃ r s, Response 6 31 33 h r s (thirdDrive h u v z) (-J) := by
  refine response_of_tail (c:=d) (w:=l) (by decide) (by decide) (by decide)
    (fun i hi => a.sixth i (by omega)) ?_
  unfold Agree
  rw [thirdDrive,← a.change,map_neg,mul_neg,neg_mul,sub_neg_eq_add]
  exact a.three

end J2.ThreeNinetyOne.Eleven
