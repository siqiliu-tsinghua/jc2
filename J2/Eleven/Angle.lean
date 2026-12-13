module

public import J2.Eleven.Second
public import J2.GD.Reflection

/-! # A necessary degree bound incompatible with the elevenfold bracket -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Eleven

variable {K : Type*} [Field K] {f g l : Polynomial K} {A U : Polynomial K} {r s t b : K} {B N p q S T : Polynomial K} {κ k c : K} {m : ℕ}
open GD

theorem normalize_reflect {n : ℕ} (ha : A.natDegree = n+1) (hz : A.coeff 0 = 0) :
    let u := A.leadingCoeff⁻¹
    let f := reflect (n+1) (C u*A)
    u ≠ 0 ∧ f.coeff 0 = 1 ∧ f.natDegree ≤ n := by
  intro u f
  have hu : u ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr (by
    intro e; simp [e] at ha))
  refine ⟨hu,?_,?_⟩
  · rw [show f = _ from rfl,coeff_reflect,revAt_le (Nat.zero_le _),Nat.sub_zero,coeff_C_mul,
      ← ha,coeff_natDegree]
    exact inv_mul_cancel₀ (by simpa [u] using hu)
  apply Nat.le_of_lt_succ
  apply degree_drop (natDegree_reflect_le.trans (max_le le_rfl
    ((natDegree_C_mul_le ..).trans ha.le))) _ (Nat.succ_pos _)
  rw [coeff_reflect,revAt_le le_rfl,Nat.sub_self,coeff_C_mul,hz,mul_zero]

theorem Angle.corner (h : Angle A B κ) :
    Corner (reflect 9 (C A.leadingCoeff⁻¹*A)) (reflect 12 (C B.leadingCoeff⁻¹*B)) := by
  obtain ⟨ha,hf,hf'⟩ := normalize_reflect (n := 8) h.da h.za
  obtain ⟨hb,hg,hg'⟩ := normalize_reflect (n := 11) h.db h.zb
  let a := A.leadingCoeff⁻¹
  let b := B.leadingCoeff⁻¹
  let f := reflect 9 (C a*A)
  let g := reflect 12 (C b*B)
  have hc := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha hb) h.ne)
  have hw : theta 4 3 (C a*A) (C b*B) = C (a*b*κ)*X^2 := by
    rw [theta_eq,derivative_C_mul,derivative_C_mul,map_mul,map_mul]
    push_cast
    linear_combination X*C a*C b*h.eqn
  have hh := reflect_theta (i := 9) (j := 12) ((natDegree_C_mul_le a A).trans h.da.le)
    ((natDegree_C_mul_le b B).trans h.db.le) (by decide : 4*9 = 3*12)
  rw [hw,reflect_C_mul,reflect_monomial,revAt_le (by decide)] at hh
  have he : theta 4 3 f g = C (-(a*b*κ))*X^19 := by
    rw [map_neg,neg_mul]; exact (neg_eq_iff_eq_neg.mp hh.symm)
  have hd := theta_le 4 3 f g
  rw [he,natDegree_C_mul hc,natDegree_X_pow] at hd
  change f.natDegree ≤ 8 at hf'
  change g.natDegree ≤ 11 at hg'
  change Corner f g
  refine ⟨hf,hg,by omega,by omega,_,hc,?_⟩
  rw [theta_eq] at he
  push_cast at he
  apply mul_left_cancel₀ X_ne_zero
  linear_combination he

theorem Angle.exclude [CharZero K] [IsAlgClosed K] {D E : Polynomial K} {e : K}
    (h : Angle A B κ) (hp : p.coeff 0 = 0) (hq : q.coeff 0 = 0)
    (hs : S.coeff 0 = 0) (ht : T.coeff 0 = 0)
    (hl : Variation 6 A B p q) (hh : Second A B p q S T)
    (hd : p.natDegree ≤ 9) (hn : p ≠ 0) (hs' : S.natDegree ≤ 9)
    (hd' : D = p+C e*derivative A)
    (he : 2*E = 2*S+2*C e*derivative p+2*C b*derivative A+C e^2*derivative (derivative A))
    (hb : (3*A*E-D^2).natDegree ≤ 12) : False := by
  obtain ⟨k,c,hk,hc⟩ := h.linear hp hq hl hd
  have hne : k ≠ 0 := fun he => hn (by simp [hk,he])
  obtain ⟨U,hu,hU⟩ := h.second hk hc hh hs ht hs'
  have hz := compare_second hk hU hd' he
  apply obstruction h.corner ((natDegree_C_mul_le ..).trans h.da.le) hu
    (b := 6*b) (s := 6*k*e) (t := 6*e^2) (r := 6*k^2) (mul_ne_zero (by norm_num) (pow_ne_zero _ hne)) (by ring)
  rw [constraint_scale,hz,← map_ofNat C (n := 60)]
  exact (natDegree_C_mul_le ..).trans ((natDegree_C_mul_le ..).trans hb)

end J2.Eleven
