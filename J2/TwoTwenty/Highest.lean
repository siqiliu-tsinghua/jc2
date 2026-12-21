module

public import J2.TwoTwenty.Remainder

/-! # Fixing the last coefficient of the second homogeneous solution -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial

variable {K : Type*} [Field K] {r s n : ℕ} {δ J : K}
  {f g F G H I U V b T : Polynomial K}

local notation "D" => GD.radial

theorem First.v_one (h : First r s δ f g F G U V) :
    6*V.coeff 1 = 27*U.coeff 1+3*δ := by
  have he := congrArg (fun p : Polynomial K => p.coeff 1) h.source
  simp only [coeff_ofNat_mul,coeff_add,GD.radial_coeff,Nat.cast_one,coeff_C_mul,coeff_X_one] at he
  linear_combination he

theorem First.top (h : First r s δ f g F G U V) (hf : f.natDegree ≤ n) :
    F.coeff (n+1) = ((r:K)*V.coeff 1-(n:K)*U.coeff 1)*f.coeff n := by
  rw [h.one,action,mul_assoc,coeff_sub,coeff_natCast_mul,add_comm n,
    coeff_mul_add_eq_of_natDegree_le h.dv hf,
    coeff_mul_add_eq_of_natDegree_le h.du ((GD.radial_le _).trans hf),GD.radial_coeff]
  ring

theorem top_flow (h : First r s δ f g F G U V) (hF : F.natDegree ≤ n+1) :
    (flow r 1 U V F).coeff (n+2) =
      (((r:K)-1)*V.coeff 1+(4-(n:K))*U.coeff 1)*F.coeff (n+1) := by
  rw [flow,Nat.cast_one,mul_one,add_mul,sub_mul,sub_mul,one_mul,mul_assoc,mul_assoc,
    coeff_sub,coeff_add,coeff_sub,coeff_natCast_mul,coeff_ofNat_mul,show n+2 = 1+(n+1) by omega,
    coeff_mul_add_eq_of_natDegree_le h.dv hF,coeff_mul_add_eq_of_natDegree_le h.du hF,
    coeff_mul_add_eq_of_natDegree_le h.du ((GD.radial_le _).trans hF),GD.radial_coeff]
  push_cast
  ring

theorem top_defect (U V : Polynomial K) (δ : K) :
    (defect δ U V).coeff 2 = 3*δ*(V.coeff 1-4*U.coeff 1-δ) := by
  rw [defect,mul_assoc,coeff_ofNat_mul,mul_assoc,coeff_C_mul,coeff_X_mul,coeff_sub,coeff_sub,
    coeff_ofNat_mul,coeff_C_mul,coeff_X_one]
  ring

theorem top_operator (r : ℕ) (hf : f.natDegree ≤ n) (ht : T.natDegree ≤ 23) :
    (operator r 5 0 f T).coeff (n+23) = (23*(r:K)-5*(n:K))*f.coeff n*T.coeff 23 := by
  rw [operator,Nat.cast_zero,zero_mul,sub_zero,coeff_sub,coeff_natCast_mul,coeff_natCast_mul,
    coeff_mul_add_eq_of_natDegree_le hf ((GD.radial_le _).trans ht),
    coeff_mul_add_eq_of_natDegree_le ((GD.radial_le _).trans hf) ht,GD.radial_coeff,GD.radial_coeff]
  push_cast
  ring

theorem top_second (h : First r s δ f g F G U V) (hf : f.natDegree ≤ n)
    (hF : F.natDegree ≤ n+1) (ht : T.natDegree ≤ 23)
    (hs : 5*X^21*remainder r δ U V f F H = operator r 5 0 f T) :
    5*(10*H.coeff (n+2)-
      5*((r-1:K)*V.coeff 1+(4-(n:K))*U.coeff 1)*F.coeff (n+1)-
      (r:K)*(3*δ*(V.coeff 1-4*U.coeff 1-δ))*f.coeff n) =
    (23*(r:K)-5*(n:K))*f.coeff n*T.coeff 23 := by
  have hh := top_operator r hf ht
  rw [← hs,mul_assoc,coeff_ofNat_mul,show n+23 = n+2+21 from rfl,coeff_X_pow_mul,
    remainder,coeff_sub,coeff_sub,coeff_ofNat_mul,coeff_ofNat_mul,top_flow h hF,
    mul_assoc,coeff_natCast_mul,add_comm n,coeff_mul_add_eq_of_natDegree_le h.degree_defect hf,
    top_defect] at hh
  rw [add_comm n]
  linear_combination hh

theorem LocalFrame.last [CharZero K] (h : LocalFrame r s δ J f g F G H I)
    (hv : First r s δ f g F G U V) (ht : T.natDegree ≤ 23)
    (hs : 5*X^21*remainder r δ U V f F H = operator r 5 0 f T) :
    2*T.coeff 23 = 5*δ*(δ-U.coeff 1) := by
  have hh := top_second hv h.pure.df.le h.dF ht hs
  have hF := hv.top h.pure.df.le
  have hV : V.coeff 1 = (9*U.coeff 1+δ)/2 := by linear_combination hv.v_one/6
  have hn : f.coeff (r*9/2) ≠ 0 := by
    rw [← h.pure.df,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (Good.ne_zero h.pure.f0)
  apply mul_left_cancel₀ hn
  rcases h.types with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [h.low rfl] at hh
    norm_num at hh hF
    rw [show 3*9/2 = 13 by decide]
    rw [hF,hV] at hh
    linear_combination -hh/2
  · norm_num at hh hF
    rw [show 2*9/2 = 9 by decide]
    rw [coeff_eq_zero_of_natDegree_lt ((h.small rfl).trans_lt (by decide)),hF,hV] at hh
    linear_combination -2*hh

theorem Frame.last [CharZero K] (h : Frame r s δ J f g F G H I b)
    (hv : First r s δ f g F G U V) (ht : T.natDegree ≤ 23)
    (hs : 5*X^21*remainder r δ U V f F H = operator r 5 0 f T) :
    2*T.coeff 23 = 5*δ*(δ-U.coeff 1) :=
  h.toLocalFrame.last hv ht hs

end J2.TwoTwenty
