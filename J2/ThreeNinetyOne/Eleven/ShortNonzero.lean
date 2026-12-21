module

public import J2.ThreeNinetyOne.Eleven.ShortWeight
import J2.Good.Closed
import J2.LogBlock.Mass

/-! # The scaled seventh digit is nonzero -/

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
variable {T : ResidueField O}

namespace Local

theorem low [CharP K 7] (ha : a ≠ 0) (hd : r.natDegree < n)
    (hn : n = 8 ∨ n = 16) (hh : (X-C a)^(n+1) ∣ r-X^20) : False := by
  have he : Agree (n+1) (r.comp (X+C a)) ((X+C a)^20) := by
    obtain ⟨s,hs⟩ := hh
    refine ⟨s.comp (X+C a),?_⟩
    have he := congrArg (fun p : K[X] => p.comp (X+C a)) hs
    simpa only [sub_comp,pow_comp,X_comp,mul_comp,C_comp,add_sub_cancel_right] using he
  have h := he.coeff (show n < n+1 by omega)
  rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_comp,natDegree_X_add_C,mul_one]; exact hd),
    coeff_X_add_C_pow] at h
  have hu := (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ ha)
  have hh := (CharP.cast_eq_zero_iff K 7 _).mp hu
  rcases hn with rfl|rfl <;> revert hh <;> decide

theorem remainder [CharP K 7] (ha : a ≠ 0) (dh : h.natDegree < n)
    (hn : n = 8 ∨ n = 16) (df : f.natDegree = 0)
    (hh : (X-C a)^(n+1) ∣ h*(X^28*f)-X^48) : False := by
  have hc : IsCoprime ((X-C a)^(n+1)) (X^28) := by
    apply IsCoprime.pow_left
    apply IsCoprime.symm
    apply LogBlock.coprime_linear
    rw [eval_pow,eval_X]
    exact pow_ne_zero _ ha
  rw [show h*(X^28*f)-X^48 = (h*f-X^20)*X^28 by ring] at hh
  exact low ha (natDegree_mul_le.trans_lt (by rw [df,add_zero]; exact dh)) hn
    (hc.dvd_of_dvd_mul_right hh)

theorem unique [IsAlgClosed K] (dg : g.natDegree ≤ 6)
    (hm : ∀ b, (f*g).IsRoot b → 4 ≤ g.rootMultiplicity b)
    (hr : (f*g).IsRoot a) (hf : f = (X-C a)^i*r) (hg : g = (X-C a)^g.rootMultiplicity a*t)
    (hu : r.eval a ≠ 0) (hv : t.eval a ≠ 0) : (r*t).natDegree = 0 := by
  have hn : t ≠ 0 := fun h => hv (by rw [h,eval_zero])
  have hd := hm a hr
  have de := congrArg natDegree hg
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero a)) hn,natDegree_pow,natDegree_X_sub_C,
    mul_one] at de
  have hr' : r*t ≠ 0 := mul_ne_zero (fun h => hu (by rw [h,eval_zero])) hn
  by_contra he
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_root (r*t) (by simp [degree_eq_natDegree hr',he])
  have hne : b ≠ a := by rintro rfl; exact mul_ne_zero hu hv (by simpa [IsRoot] using hb)
  have hl : (f*g).IsRoot b := by
    rw [hf,hg,mul_mul_mul_comm]
    simp [IsRoot, hb.eq_zero]
  have h₁ := hm b hl
  have h₂ := J2.order_le_degree t b
  have h₃ : ¬ ((X-C a)^g.rootMultiplicity a).IsRoot b := by
    simp only [IsRoot,eval_pow,eval_sub,eval_X,eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr hne)
  have hx := congrArg (fun p : K[X] => p.rootMultiplicity b) hg
  simp only [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero a)) hn),
    rootMultiplicity_eq_zero h₃,zero_add] at hx
  omega

end Local

theorem Frame.nonzero [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 7]
    (fr : Frame O f g δ P Q D) (y : Source O f g h v z c e) : D ≠ 0 := by
  intro hD
  let := Good.closed_residue O
  have hh : P*Q ≠ 1 := by
    intro hh
    have hd := congrArg natDegree hh
    rw [natDegree_mul fr.left_ne fr.right_ne,natDegree_one] at hd
    exact fr.active hD (by rw [eq_C_of_natDegree_eq_zero (show P.natDegree = 0 by omega),fr.p,map_one])
      (by rw [eq_C_of_natDegree_eq_zero (show Q.natDegree = 0 by omega),fr.q,map_one])
  have hc : (P*Q).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero,eval_mul,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,
      fr.p,fr.q,one_mul]
  obtain ⟨t,ht,hm⟩ := Good.get_root hc hh
  have hr := (rootMultiplicity_pos (mul_ne_zero fr.left_ne fr.right_ne)).mp hm
  obtain ⟨_,F,G,H,n,hf,hu,hg,hv,hn,dh,hd⟩ := fr.residue y hD hr
  have df := Local.unique fr.dq (fun _ h => (fr.residue y hD h).1) hr hf hg hu hv
  rw [show X^7*F*(X^21*G) = X^28*(F*G) by ring] at hd
  exact Local.remainder ht dh hn df hd

end Short

end J2.ThreeNinetyOne.Eleven
