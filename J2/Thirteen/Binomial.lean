module

public import J2.ThreeFives.Binomial
public import J2.GD.Terminal
public import J2.Residue.FirstVariation

/-! # The seventeenth-order obstruction to a missing cubic square-root coefficient -/

@[expose] public section
noncomputable section
namespace J2.Thirteen
open Polynomial GD Residue

variable {K : Type*} [Field K] [CharZero K] {A B T W R f g l : K[X]}
    {u J a b c d : K}

open ThreeFives.Quintic

theorem truncated (h : GD.Jet 5 2 16 (T^2+X^4*B) g)
    (h0 : T.eval 0 = 1) (dT : T.natDegree ≤ 2) (dB : B.natDegree = 1)
    (dg : g.natDegree ≤ 13) : ∃ W : K[X], W.natDegree ≤ 1 ∧ 8*g = approx T B+X^12*W := by
  have hd : X^12 ∣ (8*g+approx T B)*(8*g-approx T B) := by
    obtain ⟨P,hP⟩ := h.agree
    obtain ⟨Q,hQ⟩ := truncation T B
    refine ⟨X^4*(64*P-Q)+40*B^3*T^4,?_⟩
    linear_combination 64*hP-hQ
  have hz : (8*g+approx T B).eval 0 ≠ 0 := by
    norm_num [approx,h.value,h0]
  obtain ⟨w,hw⟩ := (GD.xpow_cancel hz).mp hd
  have dw : w.natDegree ≤ 1 := by
    have hv : (X^12*w).natDegree ≤ 13 := by
      rw [← hw]
      unfold approx
      compute_degree
      omega
    by_cases hw : w = 0
    · rw [hw,natDegree_zero]; decide
    rw [mul_comm,natDegree_mul hw (by simp),natDegree_X_pow] at hv
    omega
  exact ⟨w,dw,by linear_combination hw⟩


theorem seventeenth (h : Jet 5 2 17 (T^2+X^4*B) g) (h₀ : T.eval 0 = 1)
    (dt : T.natDegree ≤ 2) (db : B.natDegree = 1) (dg : g.natDegree ≤ 13) : False := by
  obtain ⟨W,dw,hw⟩ := truncated (h.lower (by decide)) h₀ dt db dg
  have hd : X^5 ∣ T^4*(16*W*T-40*B^3)+X^4*(40*W*B*T^3-95*B^4*T^2) := by
    rw [← mul_dvd_mul_iff_left (show (X:K[X])^12 ≠ 0 by simp),← pow_add]
    obtain ⟨P,hP⟩ := h.agree
    refine ⟨64*P+X^3*(64*B^5-30*W*B^2*T)-X^7*W^2,?_⟩
    have he : (8*g)^2 = (approx T B+X^12*W)^2 := by rw [hw]
    unfold approx at he
    linear_combination 64*hP-he
  have ht : X^4 ∣ T^4*(16*W*T-40*B^3) := by
    obtain ⟨V,hV⟩ := hd
    exact ⟨X*V-(40*W*B*T^3-95*B^4*T^2),by linear_combination hV⟩
  rw [xpow_cancel (by rw [eval_pow,h₀,one_pow]; exact one_ne_zero)] at ht
  have he := eq_zero_of_dvd_of_natDegree_lt ht (by rw [natDegree_X_pow]; compute_degree; omega)
  rw [he,mul_zero,zero_add,show 5 = 4+1 from rfl,pow_add,pow_one,
    mul_dvd_mul_iff_left (by simp : (X:K[X])^4 ≠ 0)] at hd
  have hv := congrArg (eval (0:K)) he
  have ht' := X_dvd_iff.mp hd
  rw [coeff_zero_eq_eval_zero] at ht'
  norm_num [h₀] at hv ht'
  have hb : B.eval 0 = 0 := by
    by_contra hne
    apply pow_ne_zero 4 hne
    linear_combination ht'/5-(B.eval 0/2)*hv
  have hh : X^3 ∣ W := by
    have hB := pow_dvd_pow_of_dvd (X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero] : B.coeff 0 = 0)) 3
    rw [← xpow_cancel (show (16*T).eval 0 ≠ 0 by norm_num [h₀]),mul_comm (16*T),mul_left_comm W,
      ← mul_assoc,sub_eq_zero.mp he]
    exact dvd_mul_of_dvd_right hB _
  have hw' := eq_zero_of_dvd_of_natDegree_lt hh (by rw [natDegree_X_pow];omega)
  rw [hw',mul_zero,zero_mul,zero_sub,neg_eq_zero] at he
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (ne_zero_of_natDegree_gt (by omega :
    0 < B.natDegree))) he

theorem cubic (h : Terminal 2 5 13 5 18 A B f g u J) (hl : Jet 1 2 4 f l) :
    l.coeff 3 ≠ 0 := by
  obtain ⟨s,hs,he⟩ := h.bracket
  have hh := theta_le 5 2 f g
  rw [he,natDegree_C_mul hs,natDegree_X_pow] at hh
  have df : f.natDegree = 5 := by have := h.small.low; have := h.large.low; omega
  have dg : g.natDegree ≤ 13 := by have := h.large.low; omega
  intro hz
  let U := 1+C (l.coeff 1)*X+C (l.coeff 2)*X^2
  have du : U.natDegree ≤ 2 := by unfold U; compute_degree!
  have hu : U.eval 0 = 1 := by simp [U]
  have ha : Agree 4 l U := by
    apply Agree.of_coeff
    intro i hi
    have h₀ : l.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,hl.value]
    interval_cases i <;> norm_num [U,coeff_add,coeff_C_mul,coeff_X,coeff_X_pow,coeff_one,h₀,hz]
  have hd : X^4 ∣ f-U^2 := by
    obtain ⟨M,hM⟩ := ha.pow 2
    obtain ⟨N,hN⟩ := hl.agree
    rw [pow_one] at hN
    exact ⟨M-N,by linear_combination hM-hN⟩
  obtain ⟨V,hV⟩ := hd
  have dV : V.natDegree = 1 := by
    have dh := natDegree_sub_eq_left_of_natDegree_lt (show (U^2).natDegree < f.natDegree by
      rw [natDegree_pow,df]; omega)
    have hn : V ≠ 0 := by intro h; rw [hV,h,mul_zero,natDegree_zero,df] at dh; omega
    rw [hV,natDegree_mul (by simp) hn,natDegree_X_pow,df] at dh
    omega
  have ht : Jet 5 2 17 f g := h.jet.lower (by decide)
  rw [show f = U^2+X^4*V by linear_combination hV] at ht
  exact seventeenth ht hu du dV dg

theorem detected (h : Terminal 2 5 13 5 18 A B f g u J) :
    ¬ NoResidue (A^2) (X*B) := by
  rintro ⟨R,hr,hdiv⟩
  rw [natDegree_pow,h.da] at hr
  obtain ⟨l,hl⟩ := jet_exists (f := f) 1 4 h.rp h.jet.base
  apply cubic h hl
  apply h.missing (R := R) (w := 1) (p := 1) (j := 2) (d := 3)
    (by decide) (by decide) (by decide) rfl rfl _ _ _ hl
  · exact degree_le_natDegree.trans_lt (by exact_mod_cast (show R.natDegree < 2*(2*13) by omega))
  · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · simpa using hdiv

end J2.Thirteen
