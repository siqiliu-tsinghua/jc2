module

public import J2.Light.Pair
public import J2.Residue.Lead

/-! # Finite inversion along a nonzero Puiseux center -/

@[expose] public section
noncomputable section
namespace J2.Light
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q U V : Plane K} {s l n m M : ℕ} {p q : Polynomial K}

theorem Deep.subst_dvd (h : Deep l n P) (hu : x K ∣ U) (hv : x K^l ∣ V) :
    x K^n ∣ subst U V P := by
  rw [P.as_sum,map_sum]
  apply Finset.dvd_sum
  intro d hd
  have hh := h _ hd
  rw [wt_inward,one_mul,← Nat.cast_mul] at hh
  rw [monomial_pair,map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y]
  apply dvd_mul_of_dvd_right
  apply (pow_dvd_pow (x K) (show n ≤ d 0+l*d 1 by omega)).trans
  rw [pow_add,pow_mul]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd hu _) (pow_dvd_pow_of_dvd hv _)

theorem subst_dvd_of_nonconstant
    (hv : border V ≠ Polynomial.C ((border V).coeff 0))
    (hd : x K^n ∣ subst (x K) V P) : x K^n ∣ P := by
  induction n generalizing P with
  | zero => simp
  | succ n ih =>
    have hb := map_dvd border hd
    rw [map_pow,border_x,zero_pow (by omega),zero_dvd_iff,border_subst,
      Polynomial.comp_eq_zero_iff] at hb
    obtain ⟨Q,rfl⟩ := x_dvd (hb.resolve_right (fun h => hv h.2))
    rw [map_mul,subst_x,pow_succ',mul_dvd_mul_iff_left (X_ne_zero _)] at hd
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih hd)

open Polynomial in
theorem comp_divides (p : Polynomial K) {u v : Polynomial K} : u-v ∣ p.comp u-p.comp v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_comp,add_comp,add_sub_add_comm]
    exact dvd_add hp hq
  | monomial i c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,mul_comp,mul_comp,C_comp,C_comp,
      pow_comp,pow_comp,X_comp,X_comp,← mul_sub]
    exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow u v i) _

open Polynomial in
theorem invert_arc (p : Polynomial K) (l : ℕ) :
    ∃ q : Polynomial K, q.eval 0 = p.eval 0 ∧ Polynomial.X^l ∣ q-p.comp (Polynomial.X*q) := by
  induction l with
  | zero => exact ⟨p,rfl,by simp⟩
  | succ l ih =>
    obtain ⟨q,_,hq⟩ := ih
    refine ⟨p.comp (Polynomial.X*q),by simp,?_⟩
    apply dvd_trans _ (comp_divides p)
    rw [← mul_sub,pow_succ']
    exact mul_dvd_mul_left _ hq

theorem subst_along_arc (U V : Plane K) (p : Polynomial K) :
    subst U V (along p) = Polynomial.aeval U p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | monomial i c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,along_C,along_X,map_mul,
      map_pow,subst_C,subst_x,map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C]
    rfl

theorem arc_error (hq : Polynomial.X^l ∣ q-p.comp (Polynomial.X*q)) :
    let I := along q + x K^l*y K
    x K^l ∣ I-Polynomial.aeval (x K*I) p := by
  intro I
  have hh := map_dvd along hq
  have he : along (p.comp (Polynomial.X*q)) = Polynomial.aeval (x K*along q) p := by
    unfold along
    rw [Polynomial.aeval_comp,map_mul,Polynomial.aeval_X]
  rw [map_pow,along_X,map_sub,he] at hh
  have hd : x K^l ∣ Polynomial.aeval (x K*along q) p - Polynomial.aeval (x K*I) p := by
    apply dvd_trans _ (show x K*along q-x K*I ∣ _ from ?_)
    · rw [← mul_sub,show along q-I = -(x K^l*y K) by dsimp [I]; ring]
      exact dvd_mul_of_dvd_right (dvd_neg.mpr (dvd_mul_right _ _)) _
    clear hq hh he
    induction p using Polynomial.induction_on' with
    | add p r hp hr =>
      rw [map_add,map_add,add_sub_add_comm]
      exact dvd_add hp hr
    | monomial i c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_mul,map_pow,map_pow,
        Polynomial.aeval_X,Polynomial.aeval_X,Polynomial.aeval_C,Polynomial.aeval_C,← mul_sub (algebraMap K (Plane K) c)]
      exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow (x K*along q) (x K*I) i) _
  rw [show I-Polynomial.aeval (x K*I) p =
      (along q-Polynomial.aeval (x K*along q) p)+x K^l*y K+
        (Polynomial.aeval (x K*along q) p-Polynomial.aeval (x K*I) p) by dsimp [I]; ring]
  exact dvd_add (dvd_add hh (dvd_mul_right _ _)) hd

theorem arc_change [CharZero K] (hs : 0 < s) (hl : 0 < l) (hq : q.eval 0 ≠ 0) :
    let I := along q + x K^l*y K
    ∃ D : Plane K, I^s = along q^s+x K^l*D ∧
      border D ≠ Polynomial.C ((border D).coeff 0) := by
  intro I
  let U := ∑ i ∈ Finset.range s, I^i * along q^(s-1-i)
  have hu : border U = (s:Polynomial K)*Polynomial.C (q.eval 0)^(s-1) := by
    simp only [U,I,map_sum,map_mul,map_pow,map_add,border_x,border_along,
      zero_pow hl.ne',zero_mul,add_zero,geom_sum₂_self]
  refine ⟨U*y K,?_,?_⟩
  · have he : U*(I-along q) = I^s-along q^s := geom_sum₂_mul ..
    rw [show I-along q = x K^l*y K by dsimp [I]; ring] at he
    linear_combination -he
  · have hn : (s:Polynomial K)*Polynomial.C (q.eval 0)^(s-1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hs.ne') (pow_ne_zero _ (Polynomial.C_ne_zero.mpr hq))
    rw [map_mul,hu,border_y,Polynomial.coeff_mul_X_zero,map_zero]
    exact mul_ne_zero hn Polynomial.X_ne_zero

theorem deep_arc (h : Deep l n (subst (x K) (y K+along p) P))
    (hq : Polynomial.X^l ∣ q-p.comp (Polynomial.X*q)) :
    let I := along q+x K^l*y K
    x K^n ∣ subst (x K*I) I P := by
  intro I
  have hd := h.subst_dvd (dvd_mul_right _ I) (arc_error hq)
  change x K^n ∣ subst (x K*I) (I-Polynomial.aeval (x K*I) p) _ at hd
  rwa [subst_subst,subst_x,map_add,subst_y,subst_along_arc,sub_add_cancel] at hd

end J2.Light
