module

public import J2.ThreeNinetyOne.Eleven.ShortCluster

/-! # Two digits of the local weight at the outer scale -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Short

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic
local notation "L" => Good.linear

variable {δ : K} {P Q : Polynomial (ResidueField O)}

variable {T : ResidueField O} {r₁ s₁ : K[X]}

namespace Local
variable [CharZero K] [CharP (ResidueField O) 7]
theorem two_digits {b : ℤ} (hr : Red O a 0) (he : (b:K) = 7*a) :
    (49:ℤ) ∣ b := by
  have hh : Red O (b:K) 0 := by simpa [he] using (Red.ofNat O 7).mul hr
  obtain ⟨d,rfl⟩ := (CharP.intCast_eq_zero_iff (ResidueField O) 7 b).mp ((Red.int O b).unique hh)
  norm_num at he
  rw [← he] at hr
  have hu := (CharP.intCast_eq_zero_iff (ResidueField O) 7 d).mp ((Red.int O d).unique hr)
  exact mul_dvd_mul_left 7 hu

theorem weight (fr : Frame O f g δ P Q D) (hD : D = 0)
    (ha : Red O a (-1)) (hb : Red O b B) (he : 49*a*δ^21*b = 5*i-4*j)
    (hi : i ≤ 15) (hj : j ≤ 6) (hn : i+j = n+1) :
    4 ≤ j ∧ (n = 8 ∨ n = 16) ∧ B = 0 := by
  have h : Red O (δ^21*7*a*b) 0 := by simpa [hD] using (fr.seven.mul ha).mul hb
  have hd : (49:ℤ) ∣ 5*(i:ℤ)-4*j := by
    apply two_digits h
    push_cast
    rw [← he]
    ring
  have hp := Int.emod_eq_zero_of_dvd hd
  have hh : 4 ≤ j ∧ (n = 8 ∨ n = 16) := by interval_cases j <;> omega
  refine ⟨hh.1,hh.2,?_⟩
  obtain ⟨d,hd⟩ := hd
  have he' : (5:K)*i-4*j = 49*d := by exact_mod_cast hd
  have ht : b = δ⁻¹^21*a⁻¹*d := by
    have ha' := ha.ne (neg_ne_zero.mpr one_ne_zero)
    have hn := fr.nz
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (49:K) ≠ 0) ha') (pow_ne_zero 21 hn))
    rw [he, he']
    field_simp
  apply hb.unique
  rw [ht]
  simpa using ((fr.small.pow 21).mul (ha.inv (neg_ne_zero.mpr one_ne_zero))).mul (Red.int O d)

end Local

theorem Frame.left_ne (fr : Frame O f g δ P Q D) : P ≠ 0 :=
  fun he => (zero_ne_one (α:=ResidueField O)) (by simpa [he] using fr.p)

theorem Frame.right_ne (fr : Frame O f g δ P Q D) : Q ≠ 0 :=
  fun he => (zero_ne_one (α:=ResidueField O)) (by simpa [he] using fr.q)

theorem Frame.root_ne (fr : Frame O f g δ P Q D) (hr : (P*Q).IsRoot T) : T ≠ 0 := by
  rintro rfl
  rw [IsRoot.def,eval_mul,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,
    fr.p,fr.q,mul_one] at hr
  exact one_ne_zero hr

variable [CharZero K] [CharP (ResidueField O) 7]

theorem Source.scalar (y : Source O f g h v z c e) (hn : δ ≠ 0) :
    49*charge f g*δ^21 ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) ((charge_red y.small y.large).ne (by simp)))
    (pow_ne_zero _ hn)

variable [IsAlgClosed K]

theorem Frame.residue (fr : Frame O f g δ P Q D) (y : Source O f g h v z c e)
    (hD : D = 0) (hr : (P*Q).IsRoot T) :
    4 ≤ Q.rootMultiplicity T ∧ ∃ F G H n,
      P = (X-C T)^P.rootMultiplicity T*F ∧ F.eval T ≠ 0 ∧
      Q = (X-C T)^Q.rootMultiplicity T*G ∧ G.eval T ≠ 0 ∧
      (n = 8 ∨ n = 16) ∧ H.natDegree < n ∧
      (X-C T)^(n+1) ∣ H*(X^7*F*(X^21*G))-X^48 := by
  have ht := fr.root_ne hr
  obtain ⟨F,hF,hu⟩ := J2.order_factor fr.left_ne T
  obtain ⟨G,hG,hv⟩ := J2.order_factor fr.right_ne T
  have hn := (rootMultiplicity_pos (mul_ne_zero fr.left_ne fr.right_ne)).mpr hr
  rw [rootMultiplicity_mul (mul_ne_zero fr.left_ne fr.right_ne)] at hn
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hf := fr.left
  have hg := fr.right
  rw [hF,mul_left_comm] at hf
  rw [hG,mul_left_comm] at hg
  obtain ⟨H,w,hw,dw,hw',hd⟩ := Local.at_root (y.scalar fr.nz) (y.scaled fr.nz) hf hg
    (by rw [eval_mul,eval_pow,eval_X]; exact mul_ne_zero (pow_ne_zero _ ht) hu)
    (by rw [eval_mul,eval_pow,eval_X]; exact mul_ne_zero (pow_ne_zero _ ht) hv) hn
  obtain ⟨hj,hs,hz⟩ := Local.weight fr hD (charge_red y.small y.large) (hw.coeff n) hw'
    ((J2.order_le_degree P T).trans fr.dp) ((J2.order_le_degree Q T).trans fr.dq) hn
  exact ⟨hj,F,G,H,n,hF,hu,hG,hv,hs,degree_drop (hw.degree dw) hz (by omega),hd⟩

end Short

end J2.ThreeNinetyOne.Eleven
