module

public import J2.FiveEight.Parity
public import J2.Primitive.Test

/-! # Lifting the common power relation at the original double root -/

@[expose] public section
noncomputable section
namespace J2.FiveEight
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q R U V G H : Plane K} {z J v : K}
    {f g A B : K[X]} {p q i j m n k d N : ℕ}

open scoped Classical

/-- A term of valuation i cannot affect an odd coefficient of the
axis row until a lower odd coefficient of one component occurs. -/
theorem at_axis (hp : Bound (inward 7 1) P (-((↑(7:ℕ):ℤ)*↑m))) (hd : d ≤ m) :
    (Polynomial.reflect m (axisRow P m)).coeff d = entry P (7*d) (m-d) := by
  have he : wt (inward 7 1) (idx (7*d) (m-d)) = -((↑(7:ℕ):ℤ)*↑m) := by
    rw [wt_inward,idx_left,idx_right]
    omega
  have hh := profile_coeff (homogeneous_face (inward 7 1) (-((↑(7:ℕ):ℤ)*↑m)) P)
    (by decide : (1:Fin 2) ≠ 0) (by simp) he
  rw [idx_right,coeff_face,ite_eq_left he] at hh
  rw [Nat.cast_ofNat] at hp hh
  rw [coeff_reflect,revAt_le hd,axisRow,initialCol,Nat.cast_one, Nat.cast_ofNat,hp.border_reindex]
  exact hh

namespace Mother

variable (h : Mother P Q R f J z)
include h

private theorem pad_zero (hp : EvenBelow (Polynomial.reflect 10 (axisRow P 10)) d)
    (hq : EvenBelow (Polynomial.reflect 16 (axisRow Q 16)) d)
    (hd : d%2 = 1) (hu : d ≤ 15) (hi : 0 < i) (he : 560-i = (p:ℤ)*70+q*112) :
    entry (x K^i*(P^p*Q^q)) (7*d) (80-d) = 0 := by
  by_cases hx : 7*d < i
  · exact entry_x_pow_mul hx _ _
  let l := p*10+q*16
  have hl : 7*l+i = 560 := by dsimp [l]; omega
  have he' : 0 < 80-l := by omega
  let j := d-(80-l)
  have hj : j < d := by dsimp [j]; omega
  have hj' : j%2 = 1 := by dsimp [j,l]; omega
  have hP : Bound (inward (↑(7:ℕ)) (↑(1:ℕ))) P (-((↑(7:ℕ):ℤ)*↑(10:ℕ))) := h.small
  have hQ : Bound (inward (↑(7:ℕ)) (↑(1:ℕ))) Q (-((↑(7:ℕ):ℤ)*↑(16:ℕ))) := h.large
  obtain ⟨hw,hw'⟩ := (hP.inward_power p).initial_mul (hQ.inward_power q)
  rw [hP.initial_power,hQ.initial_power] at hw'
  change axisRow (P^p*Q^q) l = axisRow P 10^p*axisRow Q 16^q at hw'
  rw [show 7*d = 7*j+i by dsimp [j]; omega,entry_pad,show 80-d = l-j by dsimp [j]; omega,
    ← at_axis (d := j) (m := l) hw (by dsimp [j]; omega),hw']
  unfold l
  rw [reflect_mul _ _ (by rw [natDegree_pow,h.left_degree]) (by rw [natDegree_pow,h.right_degree]),
    reflect_power h.left_degree.le,reflect_power h.right_degree.le]
  exact ((hp.pow _).mul (hq.pow _)) j hj hj'

private theorem relation {W : Plane K} (hi : i ≤ 105)
    (hj : x K^176 ∣ localJac 70 560 P (x K^i*W)) :
    RowRel 70 (560-i) (f^5) (border W) := by
  have h₁ := localJac_pad (by omega : (560:ℤ)-i ≤ 560) 70 P W
  rw [show ((560:ℤ)-(560-i)).toNat = i by omega] at h₁
  obtain ⟨T,hT⟩ := hj
  rw [h₁,show 176 = i+(176-i) by omega,pow_add,mul_assoc] at hT
  have hh := mul_left_cancel₀ (pow_ne_zero i (show x K ≠ 0 from MvPolynomial.X_ne_zero _)) hT
  have hb := congrArg border hh
  rw [border_localJac,h.first,map_mul,map_pow border,border_x,zero_pow (by omega : 176-i ≠ 0),
    zero_mul,sub_eq_zero] at hb
  unfold RowRel
  rw [hb]
  ring

variable [CharZero K]

private theorem correct {W : Plane K} (hi : i ≤ 105) (hw : border W ≠ 0)
    (hj : x K^176 ∣ localJac 70 560 P (x K^i*W)) :
    ∃ (p q : ℕ) (a : K), 560-i = (p:ℤ)*70+q*112 ∧
      border W = C a*border (P^p*Q^q) := by
  have hf := pow_ne_zero 5 h.monic.ne_zero
  have hr := h.relation hi hj
  have hu : Primitive.Rigid 5 14 (f^5) := Primitive.rigid (B := 7) (k := 2) (m := 5)
    (a := z) (by decide) (by decide) hf (by rw [natDegree_pow,h.degree]) (by decide)
    (by rw [order_pow h.monic.ne_zero,h.light]) (by rw [order_pow h.monic.ne_zero,h.heavy])
    (by decide)
  obtain ⟨p,q,he,_⟩ := Primitive.represent (r := 5) (s := 8) (D := 14)
    (by decide) (by decide) (by decide) (by decide) (hu hw hr) (by omega) (by omega)
  have hp : RowRel 70 70 (f^5) (f^5) := rfl
  have hq : RowRel 70 112 (f^5) (f^8) := by
    norm_num [RowRel,derivative_pow, map_ofNat]
    ring
  change 560-(i:ℤ) = p*70+q*112 at he
  have ht := (hp.pow p).mul (hq.pow q)
  rw [← he] at ht
  obtain ⟨a,_,ha⟩ := hr.unique ht (by decide) hf hw
    (mul_ne_zero (pow_ne_zero p hf) (pow_ne_zero q (pow_ne_zero 8 h.monic.ne_zero)))
  exact ⟨p,q,a,he,by rw [ha,map_mul,map_pow,map_pow,h.first,h.second]⟩

private theorem compare_axis (h₁ : EvenBelow (Polynomial.reflect 10 (axisRow P 10)) d)
    (h₂ : EvenBelow (Polynomial.reflect 16 (axisRow Q 16)) d)
    (hd : d%2 = 1) (hu : d ≤ 15) {Y : Plane K} (hi : 0 < i) (hY : x K^i ∣ Y)
    (hj : x K^176 ∣ localJac 70 560 P Y) :
    entry Y (7*d) (80-d) = 0 := by
  induction hn : 106-i using Nat.strong_induction_on generalizing i Y with
  | h n ih =>
    by_cases ht : 105 < i
    · exact x_dvd_entry hY (by omega) _
    obtain ⟨W,rfl⟩ := hY
    by_cases hw : border W = 0
    · obtain ⟨Z,rfl⟩ := x_dvd hw
      apply ih (106-(i+1)) (by omega) (i := i+1) (by omega) _ hj rfl
      exact ⟨Z,by rw [pow_succ,mul_assoc]⟩
    obtain ⟨p,q,a,he,ha⟩ := h.correct (by omega) hw hj
    let T := MvPolynomial.C a*(x K^i*(P^p*Q^q))
    have hu₁ : x K^(i+1) ∣ x K^i*W-T := by
      obtain ⟨Z,hz⟩ := x_dvd (P := W-MvPolynomial.C a*(P^p*Q^q))
        (by rw [map_sub,map_mul,border_C,ha,sub_self])
      refine ⟨Z,?_⟩
      unfold T
      rw [pow_succ]
      linear_combination x K^i*hz
    have hT : x K^176 ∣ localJac 70 560 P T := by
      have he' := localJac_correction (i := p) (j := q) he (by omega : (560:ℤ)-i ≤ 560) P Q a
      have heq : localJac 70 112 P Q = MvPolynomial.C J*x K^176 := h.equation
      rw [show ((560:ℤ)-(560-i)).toNat = i by omega,heq] at he'
      unfold T
      rw [he']
      repeat' first | exact dvd_refl _ | apply dvd_mul_of_dvd_right
    have hg := ih (106-(i+1)) (by omega) (i := i+1) (by omega) hu₁
      (by rw [localJac_sub]; exact dvd_sub hj hT) rfl
    unfold T at hg
    rw [entry_sub,entry_scale,h.pad_zero h₁ h₂ hd hu hi he,mul_zero,sub_zero] at hg
    exact hg

/-- Up to the first potentially odd term, the two powers agree, including
their constant terms. Each correction is a translate of a product of
the original two outputs, with a positive even shift on this row. -/
theorem contact (h₁ : EvenBelow (Polynomial.reflect 10 (axisRow P 10)) d)
    (h₂ : EvenBelow (Polynomial.reflect 16 (axisRow Q 16)) d)
    (hd : d = 0 ∨ d%2 = 1) (hu : d ≤ 15) :
    (Polynomial.reflect 10 (axisRow P 10)^8).coeff d =
      (Polynomial.reflect 16 (axisRow Q 16)^5).coeff d := by
  have hc : x K^1 ∣ P^8-Q^5 := by
    rw [pow_one]
    apply x_dvd
    rw [map_sub,map_pow,map_pow,h.first,h.second,← pow_mul,← pow_mul]
    exact sub_self _
  have hj : x K^176 ∣ localJac 70 560 P (P^8-Q^5) := by
    have heq : localJac 70 112 P Q = MvPolynomial.C J*x K^176 := h.equation
    have hp : localJac 70 560 P (P^8) = 0 := by
      rw [show (560:ℤ) = ↑(8:ℕ)*70 by decide,localJac_pow]
      rw [show localJac 70 70 P P = 0 by unfold localJac; ring,mul_zero]
    rw [localJac_sub,hp,zero_sub,dvd_neg,show (560:ℤ) = ↑(5:ℕ)*112 by decide,
      localJac_pow,heq]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hv : entry (P^8-Q^5) (7*d) (80-d) = 0 := by
    rcases hd with rfl|hd
    · exact x_dvd_entry hc (by decide) _
    exact h.compare_axis h₁ h₂ hd hu (by decide) hc hj
  rw [entry_sub,sub_eq_zero] at hv
  have hP : Bound (inward (↑(7:ℕ)) (↑(1:ℕ))) P (-((↑(7:ℕ):ℤ)*↑(10:ℕ))) := h.small
  have hQ : Bound (inward (↑(7:ℕ)) (↑(1:ℕ))) Q (-((↑(7:ℕ):ℤ)*↑(16:ℕ))) := h.large
  rw [← reflect_power h.left_degree.le,← reflect_power h.right_degree.le]
  unfold axisRow
  rw [← hP.initial_power,← hQ.initial_power]
  rw [← at_axis (m := 8*10) (hP.inward_power 8) (by omega),
    ← at_axis (m := 5*16) (hQ.inward_power 5) (by omega)] at hv
  exact hv

end Mother

end J2.FiveEight
