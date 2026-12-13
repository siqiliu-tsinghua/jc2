module

public import J2.ThreeFives.First

/-! # Second variation of the first angular correction -/

@[expose] public section
noncomputable section
namespace J2.ThreeFives
open Polynomial

variable {K : Type*} [Field K] {r s e i j k m n : ℕ} {J a b c L d h u v : K}
    {f g F G H I A B T W U V Z : Polynomial K}
local notation "D" => GD.radial

def residual (r : ℕ) (v : K) (F H : Polynomial K) := 2*H-flow r 1 v F

set_option maxHeartbeats 1800000 in
theorem transported (r s : ℕ) (v : K) (f g F G : Polynomial K) :
    linear r s 2 f g (flow r 1 v F) (flow s 1 v G) +
      pair r s 1 1 F (flow s 0 v g) + pair r s 1 1 (flow r 0 v f) G =
      C v*X*(5*((r:Polynomial K)+(s:Polynomial K))*linear r s 1 f g F G-2*D (linear r s 1 f g F G)) := by
  simp only [linear,pair,flow,GD.radial,derivative_mul,derivative_natCast,derivative_C,derivative_X,
    map_add,map_sub,map_zero,derivative_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,derivative_ofNat]
  ring

theorem Rows.residual_eq (h : Rows r s J u f g (flow r 0 v f) (flow s 0 v g) H I) :
    linear r s 2 f g (residual r v (flow r 0 v f) H) (residual s v (flow s 0 v g) I) =
      2*(C u*X*(C J*X^17)) := by
  have hh := transported r s v f g (flow r 0 v f) (flow s 0 v g)
  rw [h.first,mul_zero,GD.radial,map_zero,mul_zero,mul_zero,sub_zero,mul_zero] at hh
  rw [← h.second]
  simp only [residual,linear,pair,GD.radial,map_sub,derivative_mul,derivative_ofNat]
  simp only [linear,pair,GD.radial] at hh
  linear_combination -hh

theorem flow_coeff (e i : ℕ) (v : K) (f : Polynomial K) (j : ℕ) :
    (flow e i v f).coeff (j+1) = v*((5*(e:K)+i-2*j)*f.coeff j) := by
  rw [flow,mul_assoc,coeff_C_mul,coeff_X_mul,coeff_sub,add_mul,coeff_add,
    mul_assoc,← map_ofNat C,coeff_C_mul,coeff_natCast_mul,coeff_natCast_mul,
    ← map_ofNat C,coeff_C_mul,GD.radial_coeff]
  ring

theorem flow_degree (v : K) (hf : 2*f.natDegree ≤ 5*e+i) :
    2*(flow e i v f).natDegree ≤ 5*e+i+1 := by
  by_cases hz : flow e i v f = 0
  · rw [hz,natDegree_zero]; omega
  have hn := leadingCoeff_ne_zero.mpr hz
  rw [← coeff_natDegree] at hn
  generalize (flow e i v f).natDegree = n at *
  rcases n with _|n
  · omega
  rw [flow_coeff] at hn
  by_contra! hh
  have hl := le_natDegree_of_ne_zero (show f.coeff n ≠ 0 by
    intro he
    rw [he,mul_zero,mul_zero] at hn
    exact hn rfl)
  have he : (5*(e:K)+i) = 2*n := by
    have ht := congrArg (fun i : ℕ => (i:K)) (by omega : 5*e+i = 2*n)
    push_cast at ht
    exact ht
  exact hn (by rw [he,sub_self,zero_mul,mul_zero])

theorem residual_degree (v : K) (hF : 2*F.natDegree ≤ 5*e+1) (hH : 2*H.natDegree ≤ 5*e+2) :
    2*(residual e v F H).natDegree ≤ 5*e+2 := by
  have hb := flow_degree v hF
  have ht := natDegree_C_mul_le (2:K) H
  rw [map_ofNat] at ht
  have hd := natDegree_sub_le (2*H) (flow e 1 v F)
  unfold residual
  omega

end J2.ThreeFives
