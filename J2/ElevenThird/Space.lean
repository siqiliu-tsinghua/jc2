module

public import J2.ElevenThird.Degree
public import J2.ElevenFive.Reduction

/-! # Independent high columns replacing the two resonant coefficients -/

@[expose] public section
noncomputable section
namespace J2.ElevenThird
open Polynomial GD ElevenFive

variable {K : Type*} [Field K] {A B p q S T U V N Z F G f g l R L W H I : K[X]}
    {κ J u v a b c d r : K} {i j k m n : ℕ}


def Reduced (I : K[X]) :=
  X^2 ∣ I ∧ I.natDegree ≤ 53 ∧ I.coeff 20 = 0 ∧ I.coeff 49 = 0

/-- Two independent columns at the resonances in characteristic 29. -/
def transportSum (A B I : K[X]) (a b : K) :=
  theta 5 3 A I+C a*(X^29*A*B)+C b*X^32

def output (A B I : K[X]) (a b : K) := X^3*A^2*transportSum A B I a b

def Source (A B T : K[X]) :=
  ∃ I a b, Reduced I ∧ (T+output A B I a b).natDegree ≤ 30

theorem rev_le (hf : f.natDegree ≤ n) : (reflect n f).natDegree ≤ n :=
  natDegree_reflect_le.trans (max_le le_rfl hf)

theorem rev_unit (hf : f.natDegree ≤ n) (hu : f.coeff 0 = 1) :
    (reflect n f).natDegree = n ∧ (reflect n f).coeff n = 1 := by
  have hz : (reflect n f).coeff n = 1 := by
    rw [coeff_reflect,revAt_le le_rfl,Nat.sub_self,hu]
  exact ⟨le_antisymm (rev_le hf) (le_natDegree_of_ne_zero (hz.trans_ne one_ne_zero)),hz⟩

theorem pure_angle (h : Pure f g J) :
    theta 5 3 (reflect 12 f) (reflect 20 g) = C (-J)*X^3 := by
  have ht := reflect_theta (i := 12) (j := 20) (h.df.le.trans (by decide))
    (h.dg.le.trans (by decide)) (by decide : 5*12 = 3*20)
  rw [h.eqn,reflect_C_mul,reflect_monomial,revAt_le (by decide)] at ht
  rw [map_neg,neg_mul]
  exact (neg_eq_iff_eq_neg.mp ht.symm)

theorem shift_theta (A B : K[X]) :
    theta 5 3 A (X^29*B) = X^29*theta 5 3 A B-87*(X^29*A*B) := by
  simp only [theta_eq,derivative_mul,derivative_pow,derivative_X]
  norm_num [map_ofNat]
  ring

theorem remove_modes (hb : B.natDegree = 20) (hm : B.coeff 20 = 1) (hz : X^2 ∣ B)
    (hi : X^2 ∣ I) (hd : I.natDegree ≤ 53) :
    Reduced (I-C (I.coeff 49)*(X^29*B)-C (I.coeff 20)*B) := by
  refine ⟨dvd_sub (dvd_sub hi (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hz _) _))
    (dvd_mul_of_dvd_right hz _),?_,?_,?_⟩
  · compute_degree
    all_goals omega
  · rw [coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_X_pow_mul',hm,
      ite_eq_right (by decide),mul_zero,mul_one,sub_zero,sub_self]
  rw [coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_X_pow_mul',
    ite_eq_left (by decide),show 49-29 = 20 by decide,hm,
    coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < 49),mul_zero,mul_one,
    sub_self,sub_zero]

theorem adjusted (he : theta 5 3 A B = C κ*X^3) (I : K[X]) (a b : K) :
    output A B (I-C a*(X^29*B)-C b*B) (-(87*a)) (a*κ) =
      column A I - C (b*κ)*(X^6*A^2) := by
  rw [output,transportSum,theta_sub,theta_sub,theta_scale,theta_scale,shift_theta,he,column]
  simp only [map_neg,map_mul,map_ofNat]
  ring

theorem from_condition [CharZero K] (h : Condition A p N H c d)
    (ha : A.natDegree = 12) (hp : p.natDegree ≤ 12)
    (hn : N.natDegree ≤ 28) (hh : H.natDegree ≤ 28)
    (hb : B.natDegree = 20) (hm : B.coeff 20 = 1) (hz : X^2 ∣ B)
    (he : theta 5 3 A B = C κ*X^3) :
    Source A B (5*target A p N H c d) := by
  obtain ⟨I,hi,hd,ht⟩ := h.bound ha hp hn hh
  let F := C (441:K)*I
  have hr := remove_modes hb hm hz (dvd_mul_of_dvd_right hi (C (441:K))) (scalar_le _ hd)
  refine ⟨F-C (F.coeff 49)*(X^29*B)-C (F.coeff 20)*B,
    -(87*F.coeff 49),F.coeff 49*κ,hr,?_⟩
  have hf : column A F = 441*column A I := by
    rw [column,theta_scale,column,map_ofNat]
    ring
  rw [adjusted he,hf,← add_sub_assoc]
  apply diff_le ht
  compute_degree
  all_goals omega

theorem rev_div (h : f.natDegree ≤ n) (hh : n+m ≤ k) : X^m ∣ reflect k f := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [coeff_reflect,revAt_le (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]

end J2.ElevenThird
