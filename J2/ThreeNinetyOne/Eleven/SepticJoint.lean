module

public import J2.ThreeNinetyOne.Eleven.SepticResidual

/-! # A common coefficient system through the seventeenth degree -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent
variable {J : K}

def combine (h r s : ℕ → K) (u v : K) (i : ℕ) :=
  conv h s i + 72 * (u*i*conv h r i + v*((i-1:ℕ):K)*conv h r (i-1))

theorem full_conv (h : K[X]) {p : ℕ → K} (hf : X^12 ∣ f)
    (he : ∀ i, f.coeff (12+i) = a*p i) (i : ℕ) :
    (h*f).coeff (12+i) = a*conv h.coeff p i := by
  obtain ⟨q,rfl⟩ := hf
  rw [mul_left_comm,add_comm,coeff_X_pow_mul,← conv_eq,conv,conv,
    acc_sum,acc_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hj := he (i-j)
  rw [add_comm,coeff_X_pow_mul] at hj
  simp only [atIndex_eq,hj]
  ring

theorem drift12 (u v : K) (hf : X^12 ∣ f) (i : ℕ) :
    (drift 12 0 u v f).coeff (12+i) = 8*(u*i*f.coeff (12+i)+
      v*((i-1:ℕ):K)*f.coeff (12+(i-1))) := by
  have hn : drift 12 0 u v f = C (8*u)*(GD.radial f-C 12*f) +
      X*(C (8*v)*(GD.radial f-C 12*f)) := by
    simp only [drift,Nat.cast_zero,Nat.cast_ofNat,map_mul,map_ofNat]
    ring
  rw [hn,show 12+i = 11+i+1 by omega,coeff_add,coeff_C_mul,coeff_sub,
    coeff_C_mul,radial_coeff,coeff_X_mul,coeff_C_mul,coeff_sub,radial_coeff,coeff_C_mul]
  cases i with
  | zero =>
    rw [show 11+0 = 11 from rfl,X_pow_dvd_iff.mp hf 11 (by decide)]
    norm_num
  | succ i =>
    rw [Nat.succ_sub_one,show 12+i = 11+i.succ by omega]
    push_cast
    ring

variable [CharZero K]

theorem Joined.mix (x : Joined h w l u v z J c e) (hh : h.coeff 0 = 1) (hi : i < 6) :
    combine h.coeff (fun j => row2 h.coeff u v z (c/J) (10+j))
      (fun j => row3 h.coeff u v z (e/J) (9+j)) u v i = 0 := by
  have h₂ : X^12 ∣ rest2 h w u v z J := x.two.eqn
  have h₃ : X^12 ∣ rest3 h l u v z J := x.three.eqn
  have h₂' := full_conv (a:=7*J) (p:=fun j => row2 h.coeff u v z (c/J) (10+j)) h h₂
    (fun j => by simpa only [← Nat.add_assoc] using x.second hh (10+j))
  have h₃' := full_conv (a:=J) (p:=fun j => row3 h.coeff u v z (e/J) (9+j)) h h₃
    (fun j => by simpa only [← Nat.add_assoc] using x.third hh (9+j))
  have hx := x.six.coeff (by omega : 12+i < 18)
  rw [mul_assoc,← map_ofNat C 7,coeff_C_mul,← map_ofNat C 9,← map_neg C,coeff_C_mul,
    drift12 _ _ (dvd_mul_of_dvd_right h₂ _),h₃',h₂',h₂'] at hx
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (7:K) ≠ 0) x.src)
  unfold combine
  linear_combination hx

structure Simultaneous (h : K[X]) (v z c e : K) : Prop where
  one : h.coeff 0 = 1
  fourth : ∀ i, 23 ≤ i → i < 55 → (h^4).coeff i = 0
  fifth : ∀ i, 28 ≤ i → i < 49 → (h^5).coeff i = 0
  mean : meanSlot h.coeff 1 v z = 0
  two : ∀ i, i < 10 → row2 h.coeff 1 v z c i = 0
  three : ∀ i, i < 9 → row3 h.coeff 1 v z e i = 0
  six : ∀ i, i < 6 → combine h.coeff (fun j => row2 h.coeff 1 v z c (10+j))
    (fun j => row3 h.coeff 1 v z e (9+j)) 1 v i = 0

theorem simultaneous (x : Lifted O f g h u v z F G H U V Z) :
    ∃ h' c e, Agree 49 h h' ∧ Simultaneous h' (v/u) (z/u^2) c e := by
  obtain ⟨h',w,l,J,c,e,hh,hf,hj⟩ := from_origin x
  have he := (hh.coeff (by decide : 0 < 49)).symm.trans x.unit
  refine ⟨h',c/J,e/J,hh,he,?_,?_,?_,?_,?_,fun i => hj.mix he⟩
  · intro i h₁ h₂
    rw [hf.coeff h₂,coeff_eq_zero_of_natDegree_lt (x.df.trans_lt h₁)]
  · intro i h₁ h₂
    rw [← (hh.pow 5).coeff h₂,x.fifth.coeff h₂,
      coeff_eq_zero_of_natDegree_lt (x.dg.trans_lt h₁)]
  · apply mean_eq he
    have hd : Good.dilate 1 h = h := by ext i; rw [coeff_dilate,one_pow,mul_one]
    have hm := x.center.scale 1 u⁻¹ 1
    rw [inv_mul_cancel₀ x.nonzero,mul_one,map_one,one_mul,hd,inv_pow,
      inv_mul_eq_div,inv_mul_eq_div] at hm
    exact hm.replace (hh.symm.lower (by decide))
  · intro i hi
    apply (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero (by norm_num : (7:K) ≠ 0) hj.src)
    rw [← hj.second he,hj.vanish2 (by omega)]
  intro i hi
  apply (mul_eq_zero.mp ?_).resolve_left hj.src
  rw [← hj.third he,hj.vanish3 (by omega)]

end Septic

end J2.ThreeNinetyOne.Eleven
