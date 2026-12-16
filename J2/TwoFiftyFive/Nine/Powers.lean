module

public import J2.TwoFiftyFive.Nine.Infinity

/-! # Exact powers for the first moment and the two centered combinations -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Nine
open Polynomial

variable {K : Type*} [Field K] {P Q R T U : Plane K} {f g D : Polynomial K} {a J : K}
    {e i j m n : ℕ}
open TwoHundred.Seven (light)
open TwoTen.Ten (cross)
variable {W : Plane K} {B : K} {b c d p : Polynomial K}
open Moment (hankel skew)

theorem exact_power {n : ℕ} (hd : p.natDegree ≤ n) (hv : X^n ∣ p) :
    p = C (p.coeff n)*X^n := by
  ext i
  rw [coeff_C_mul,coeff_X_pow]
  split
  · subst i; simp
  next h =>
    rw [mul_zero]
    rcases lt_or_gt_of_ne h with hi|hi
    · exact X_pow_dvd_iff.mp hv i hi
    exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)

theorem power_bound {n k : ℕ} (hd : ((X-C B)^k*p).natDegree ≤ k+n) :
    p.natDegree ≤ n := by
  by_cases hn : p = 0
  · simp [hn]
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero B)) hn,natDegree_pow,natDegree_X_sub_C] at hd
  omega

theorem power_top {k n : ℕ} (hd : ((X-C B)^k*p).natDegree ≤ k+n) (hv : X^n ∣ p)
    (hn : p.eval B ≠ 0) : ((X-C B)^k*p).coeff (k+n) ≠ 0 := by
  have ht := power_bound hd
  have hp : p.coeff n ≠ 0 := by
    intro hz
    apply hn
    rw [exact_power ht hv,hz,map_zero,zero_mul,eval_zero]
  have hh := (monic_X_sub_C B).pow k
  have he : ((X-C B)^k).natDegree = k := by rw [natDegree_pow,natDegree_X_sub_C,mul_one]
  have hh' := hh.coeff_natDegree
  rw [he] at hh'
  rw [coeff_mul_add_eq_of_natDegree_le he.le ht,hh',one_mul]
  exact hp

structure Powers (p b c d : Polynomial K) : Prop where
  first : p = C (p.coeff 3)*X^3
  second : hankel p b c = C ((hankel p b c).coeff 6)*X^6
  third : skew p b c d = C ((skew p b c d).coeff 9)*X^9

theorem powers (h₀ : X^3 ∣ p) (h₁ : X^3 ∣ b) (h₂ : X^3 ∣ c) (h₃ : X^3 ∣ d)
    (ha : ((X-C B)^6*p).natDegree ≤ 9)
    (hh : ((X-C B)^6*p).coeff 9 ≠ 0 →
      (hankel ((X-C B)^6*p) ((X-C B)^4*b) ((X-C B)^2*c)).natDegree ≤ 14 ∧
      (skew ((X-C B)^6*p) ((X-C B)^4*b) ((X-C B)^2*c) d).natDegree ≤ 21)
    (hn : p.eval B ≠ 0) : Powers p b c d := by
  obtain ⟨h₄,h₅⟩ := hh (power_top (n := 3) ha h₀ hn)
  have ht := Moment.hankel_scale p b c 1 (X-C B)
  have hu := Moment.skew_scale p b c d 1 (X-C B)
  simp only [one_pow,one_mul] at ht hu
  rw [ht] at h₄
  rw [hu] at h₅
  refine ⟨exact_power (power_bound ha) h₀,exact_power (power_bound h₄) ?_,
    exact_power (power_bound h₅) ?_⟩
  · rw [hankel,show (6:ℕ) = 3+3 by decide,pow_add]
    exact dvd_sub (mul_dvd_mul h₀ h₂) (mul_dvd_mul h₁ h₁)
  exact Moment.skew_dvd (k := 0) h₀ h₁ h₂ h₃

/-- The numerical part of the argument at infinity. The two choices
of upper edge yield the same bounds after reflection. -/
def Limits (W : Plane K) : Prop :=
  (coeffX W 6).natDegree ≤ 9 ∧ ((coeffX W 6).coeff 9 ≠ 0 →
    (hankel (coeffX W 6) (coeffX W 7) (coeffX W 8)).natDegree ≤ 14 ∧
    (skew (coeffX W 6) (coeffX W 7) (coeffX W 8) (coeffX W 9)).natDegree ≤ 21)

variable [CharZero K] [IsAlgClosed K] (h : OrbitData P Q f a J)
    (ht : ExchangeRows 2 P T a D) (hu : ExchangeRows 3 Q U a D)
    (hw : x K^10 ∣ Nine.pole (a^2)^9*cross 15 U-cross 10 T*W)
include h ht hu hw

theorem OrbitData.recover (hj : j ≤ 3) :
    ∃ p : Polynomial K, coeffX W (6+j) = (X-C (a^2))^(6-2*j)*p ∧ X^3 ∣ p := by
  obtain ⟨V,_,hv⟩ := h.clear ht hu hj
  let q := X-C (a^2)
  have hz : x K^(7+j) ∣ W-vertical (q^(6-2*j))*V := by
    apply x_pow_cancel (h.cross_ne ht)
    have he := dvd_mul_of_dvd_right hv (Nine.pole (a^2)^(6-2*j))
    have hh := (pow_dvd_pow _ (by omega : 7+j ≤ 10)).trans hw
    convert dvd_sub he hh using 1
    dsimp only [q]
    rw [map_pow,map_sub,vertical_X,vertical_C,mul_sub (Nine.pole _^_),← mul_assoc,
      ← pow_add,show 6-2*j+(3+2*j) = 9 by omega]
    unfold Nine.pole
    ring
  have he := coeffX_eq hz (by omega : 6+j < 7+j)
  rw [coeffX_vertical_mul] at he
  refine ⟨_,he,?_⟩
  have hv' := h.at_zero ht hu hw (Nat.le_add_right 6 j) (by omega)
  rw [he] at hv'
  exact (GD.xpow_cancel (f := q^(6-2*j)) (by simp [q,h.nz])).mp hv'

theorem OrbitData.powers (hh : Limits W) :
    ∃ p b c d : Polynomial K, coeffX W 6 = (X-C (a^2))^6*p ∧
      coeffX W 7 = (X-C (a^2))^4*b ∧ coeffX W 8 = (X-C (a^2))^2*c ∧
      coeffX W 9 = d ∧ (p.eval (a^2) ≠ 0 → Powers p b c d) := by
  obtain ⟨p,hp,hp'⟩ := h.recover ht hu hw (j := 0) (by decide)
  obtain ⟨b,hb,hb'⟩ := h.recover ht hu hw (j := 1) (by decide)
  obtain ⟨c,hc,hc'⟩ := h.recover ht hu hw (j := 2) (by decide)
  have hd := h.at_zero ht hu hw (by decide : 6 ≤ 9) le_rfl
  refine ⟨p,b,c,_,hp,hb,hc,rfl,?_⟩
  unfold Limits at hh
  norm_num only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub] at hp hb hc
  rw [hp,hb,hc] at hh
  exact Nine.powers hp' hb' hc' hd hh.1 hh.2

end J2.TwoFiftyFive.Nine
