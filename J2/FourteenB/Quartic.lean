module

public import J2.LogBlock.AtMean
public import J2.LogBlock.Digit
public import J2.Fourteen.Flip

/-! # The degree-two remainder of the centered quartic -/

@[expose] public section
noncomputable section
namespace J2.FourteenB
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {R : Type*} [CommRing R] {w f g : R[X]} {z a b c d u v l t : R}
    {i j k m n D : ℕ}

theorem quartic [Nontrivial R] (hp : f.Monic) (hd : f.natDegree = 4) :
    f = X^4+C (f.coeff 3)*X^3+C (f.coeff 2)*X^2+C (f.coeff 1)*X+C (f.coeff 0) := by
  have h₄ := hp.coeff_natDegree
  rw [hd] at h₄
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow,hd]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,h₄,map_one]
  ring

theorem remainder [Nontrivial R] (hp : f.Monic) (hd : f.natDegree = 4)
    (h : f ∣ derivative f*(X^5+C l)-C d) (h₃ : f.coeff 3 = 0) :
    6*f.coeff 0*f.coeff 2-2*f.coeff 2^3+3*f.coeff 1^2 = 0 := by
  let a := f.coeff 2
  let b := f.coeff 1
  let c := f.coeff 0
  let M := C (4*l+5*a*b)*X^3+C (6*c*a-2*a^3+3*b^2)*X^2+
    C (7*c*b+2*l*a-2*a^2*b)*X+C (4*c^2-2*c*a^2-d+l*b)
  have hh : f ∣ M := by
    obtain ⟨p,hp'⟩ := h
    refine ⟨p-(4*X^4-2*C a*X^2-3*C b*X-4*C c+2*(C a)^2),?_⟩
    have he : f = X^4+C a*X^2+C b*X+C c := by
      conv_lhs => rw [quartic hp hd,h₃,map_zero,zero_mul,add_zero]
    unfold M
    rw [he] at hp' ⊢
    simp only [map_add,derivative_C_mul,derivative_C,derivative_X_pow,derivative_X,
      Nat.cast_ofNat,map_ofNat] at hp'
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat]
    linear_combination hp'
  have hz : M = 0 := by
    by_contra hn
    have he := hp.natDegree_le_of_dvd hn hh
    have hm : M.natDegree ≤ 3 := by unfold M;compute_degree!
    omega
  have h₂ := congrArg (fun p => Polynomial.coeff p 2) hz
  simp only [M,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at h₂
  norm_num only at h₂
  simpa only [ite_false,ite_true,mul_one,mul_zero,zero_add,add_zero] using h₂

section
variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j k n m e : ℕ}
variable {u v x y z l τ : O} {r : Gauge O 2200}


variable [CharZero K]

theorem constant_unit (h : Block 0 P Q b U) (hd : red b ≠ 0)
    (h₁ : red (P.coeff 1) = 0) : red (P.coeff 0) ≠ 0 := by
  intro h₀
  have hz : (P.map red).eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_map,h₀]
  apply h.separate hd hz
  rw [← coeff_zero_eq_eval_zero,coeff_derivative,zero_add,coeff_map,h₁]
  ring

variable [CharP (ResidueField O) 5]

theorem obstruction (w : Zoom 0 P Q b U) (hp : P.natDegree = 4)
    (hq : Q.natDegree = 5) (hc : P.coeff 3 = 0) (hd : red w.d ≠ 0)
    (hj : 0 < j) (hm : j+1 ≤ 2200)
    (h₂ : LogBlock.Level (r.π^j) (w.F.coeff 2)) (h₁ : r.π^(j+1) ∣ w.F.coeff 1)
    (hw : r.π^(j+1) ∣ w.ρ) : False := by
  let φ := proj r.π (j+1)
  let := cut_nontrivial r.low (Nat.succ_pos j)
  have h₃ : w.F.coeff 3 = 0 := by
    rw [w.first.coeff w.nz] at hc
    exact (mul_eq_zero.mp hc).resolve_left (pow_ne_zero _ w.nz)
  obtain ⟨l,d,he⟩ := w.moving_remainder hq φ (r.vanish_five hm) (vanish.mpr hw)
  have hr := remainder (w.first.monic.map φ)
    (by rw [w.first.monic.natDegree_map,w.first.size,hp]) he (by rw [coeff_map,h₃,map_zero])
  have ht : φ (w.F.coeff 2)^3 = 0 := by
    rw [← map_pow,vanish]
    exact (pow_dvd_pow _ (by omega : j+1 ≤ j*3)).trans
      (by rw [pow_mul];exact pow_dvd_pow_of_dvd h₂.dvd _)
  rw [coeff_map,coeff_map,coeff_map,ht,vanish.mpr h₁,mul_zero,sub_zero,zero_pow (by decide),
    mul_zero,add_zero] at hr
  have hu : IsUnit (6:O) := by simpa using number_unit O (n:=6) (by decide)
  have hu' : IsUnit (6:LogBlock.Cut r.π (j+1)) := by simpa only [map_ofNat] using hu.map φ
  have hv := (residue_ne_zero_iff_isUnit _).mp
    (constant_unit w.block hd (r.residue h₁ (Nat.succ_pos _)))
  have hz := vanish.mp ((hu'.mul (hv.map φ)).mul_right_eq_zero.mp hr)
  have h : red (1:O) = 0 := r.deep (Nat.lt_succ_self j) (by rw [mul_one];exact hz.trans h₂.rev)
  simp at h

/-- Keep any scale already removed in an earlier cluster. -/
theorem two_scales (w : Zoom 0 P Q b U) (hp : P.natDegree = 4)
    (hq : Q.natDegree = 5) (hc : P.coeff 3 = 0) (hd : red w.d ≠ 0)
    (hj : 0 < j) (hm : j+1 ≤ 2200)
    (hθ : LogBlock.Level (r.π^k) (ρ*w.ρ)) (hw : r.π^(j+1) ∣ w.ρ)
    (hu : LogBlock.Level (r.π^(k*2+j)) (ρ^2 * P.coeff 2))
    (hv : r.π^(k*3+(j+1)) ∣ ρ^3 * P.coeff 1) : False := by
  apply obstruction w hp hq hc hd hj hm _ _ hw
  · rw [pow_add,pow_mul,w.first.coeff w.nz,hp,show 4-2 = 2 from rfl,
      ← mul_assoc,← mul_pow] at hu
    exact (((hθ.symm.pow 2).mul (LogBlock.Level.refl _)).trans hu).cancel
      (pow_ne_zero _ (hθ.nz (pow_ne_zero _ r.nz)))
  rw [pow_add,pow_mul,w.first.coeff w.nz,hp,show 4-1 = 3 from rfl,
    ← mul_assoc,← mul_pow] at hv
  exact (mul_dvd_mul_iff_left (pow_ne_zero 3 (hθ.nz (pow_ne_zero _ r.nz)))).mp
    ((mul_dvd_mul (hθ.pow 3).rev (dvd_refl _)).trans hv)

end

end J2.FourteenB
