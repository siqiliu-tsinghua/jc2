module

public import J2.ThreeFives.Obstruction
public import J2.GD.Jet.Truncate

/-! # Removing the homogeneous term by a jet of order thirteen -/

@[expose] public section
noncomputable section
namespace J2.ThreeFives
open Polynomial

variable {K : Type*} [Field K] {r s e i j k m n : ℕ} {J a b c L d h u v : K}
    {f g F G H I A B T W U V Z : Polynomial K}
local notation "D" => GD.radial

def adjust (r : ℕ) (Z : Polynomial K) (u : K) :=
  C (12*(r:K)^2)*Z+C u*X^12

theorem Test.identity (h : Test r f Z u a b) :
    X^17 ∣ C (5*u)*X^12*(f*D f)+X^13*correction r (12*r*a) (12*r*b) f -
      f*GD.theta 5 r f (adjust r Z u) := by
  convert dvd_mul_of_dvd_right h.vanish (12*(r:Polynomial K)) using 1
  rw [adjust,GD.theta_add,GD.theta_scale,GD.theta_scale,GD.theta_X_pow]
  simp only [obstruction,GD.theta,correction,map_mul,map_ofNat,map_pow,map_natCast,Nat.cast_ofNat]
  ring

theorem Test.initial (h : Test r f Z u a b) (hf : f.eval 0 = 1) :
    X^13 ∣ GD.theta 5 r f (adjust r Z u) := by
  apply (GD.xpow_cancel (by rw [hf]; exact one_ne_zero : f.eval 0 ≠ 0)).mp
  have he := (pow_dvd_pow X (show 13 ≤ 17 by decide)).trans h.identity
  have hm : X^13 ∣ C (5*u)*X^12*(f*D f)+X^13*correction r (12*r*a) (12*r*b) f := by
    refine dvd_add ?_ (dvd_mul_right ..)
    refine ⟨C (5*u)*f*derivative f,?_⟩
    rw [GD.radial]
    ring
  simpa only [sub_sub_cancel] using dvd_sub hm he

variable [CharZero K]

theorem Test.adjust_eq (h : Test r f Z u a b) (hj : GD.Jet 5 r 13 f T)
    (ht : T.natDegree < 13) : ∃ v, adjust r Z u = C v*T := by
  let W := adjust r Z u
  refine ⟨W.eval 0,sub_eq_zero.mp ?_⟩
  have hd : X^13 ∣ W-C (W.eval 0)*T := by
    apply (GD.theta_dvd_iff (m := 5) hj.base (by
      rw [eval_sub,eval_mul,eval_C,hj.value,mul_one,sub_self]) hj.den).mp
    rw [GD.theta_sub,GD.theta_scale]
    exact dvd_sub (h.initial hj.base) (dvd_mul_of_dvd_right hj.theta_eq _)
  apply eq_zero_of_dvd_of_natDegree_lt hd
  rw [natDegree_X_pow]
  exact (natDegree_sub_le ..).trans_lt (max_lt ((natDegree_add_le ..).trans_lt
    (max_lt ((natDegree_C_mul_le ..).trans_lt (by have := h.degree; omega))
      ((natDegree_C_mul_le ..).trans_lt (by rw [natDegree_X_pow]; decide))))
    ((natDegree_C_mul_le ..).trans_lt ht))

def Relation (r : ℕ) (f T : Polynomial K) (a b c v : K) :=
  ∀ i < 4, a*(partA r f).coeff i+b*(partB r f).coeff i+c*(f*D f).coeff (i+1) =
    v*(f*GD.theta 5 r f T).coeff (i+13)

theorem Case.relation (h : Case r s f g J) (hj : GD.Jet 5 r 13 f T)
    (ht : T.natDegree < 13) :
    ∃ a b c v : K, Relation r f T a b c v ∧ (a ≠ 0 ∨ b ≠ 0) := by
  obtain ⟨Z,u,a,b,hs,ha⟩ := h.witness
  obtain ⟨v,hv⟩ := hs.adjust_eq hj ht
  have hr : 12*(r:K) ≠ 0 :=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hj.den.ne')
  refine ⟨12*r*a,12*r*b,5*u,v,?_,ha.imp (mul_ne_zero hr) (mul_ne_zero hr)⟩
  have he := hs.identity
  rw [hv,GD.theta_scale,mul_left_comm f, mul_assoc (C (5*u))] at he
  intro i hi
  have hw := X_pow_dvd_iff.mp he (i+13) (by omega)
  rw [coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow_mul,coeff_C_mul,
    show i+13 = i+1+12 by omega,coeff_X_pow_mul,correction,coeff_add,coeff_C_mul,
    coeff_C_mul] at hw
  linear_combination hw

end J2.ThreeFives
