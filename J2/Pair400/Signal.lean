module

public import J2.Pair400.Mass
public import J2.TwoTwenty.Near

/-! # 首修正的射影化和因式分解 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial TwoTwenty
open scoped Classical

variable {K : Type*} [Field K] {a b c d e u v w t z J : K}
    {f g k l F G H I U V W Z : K[X]} {i j r s m n N : ℕ}

open GD
local notation "L" => Good.linear
local notation "D" => GD.radial

def beam (p v w u : K) (k : K[X]) :=
  C w*(k-C p*D k) + X*(C u*(C v*k-D k))

def signal (w u : K) := beam 5 20 w u

theorem beam_agree (h : Agree N k l) (p v w u : K) :
    Agree N (beam p v w u k) (beam p v w u l) := by
  exact ((Agree.refl _).mul (h.sub ((Agree.refl _).mul h.radial))).add
    ((Agree.refl _).mul ((Agree.refl _).mul (((Agree.refl _).mul h).sub h.radial)))

theorem beam_zero (p v w u : K) (k : K[X]) : (beam p v w u k).coeff 0 = w*k.coeff 0 := by
  simp [beam,GD.radial_coeff]

theorem beam_succ (p v w u : K) (k : K[X]) (i : ℕ) :
    (beam p v w u k).coeff (i+1) = w*(1-p*(i+1))*k.coeff (i+1) + u*(v-i)*k.coeff i := by
  rw [beam,coeff_add,coeff_C_mul,coeff_sub,coeff_C_mul,GD.radial_coeff,coeff_X_mul,
    coeff_C_mul,coeff_sub,coeff_C_mul,GD.radial_coeff,Nat.cast_add,Nat.cast_one]
  ring

def cube (w u a b : K) (m n : ℕ) : K[X] :=
  C w + C (w*((1-5*m)*a+(1-5*n)*b)+20*u)*X^1 +
  C (w*(1-5*((m:K)+n))*a*b+((20-m)*a+(20-n)*b)*u)*X^2 +
  C ((20-((m:K)+n))*a*b*u)*X^3

theorem cube_bound (w u a b : K) (m n : ℕ) : (cube w u a b m n).natDegree ≤ 3 := by
  unfold cube
  compute_degree

theorem cube_ne [CharP K 31] (hw : w ≠ 0 ∨ u ≠ 0) (a b : K) (m n : ℕ) :
    cube w u a b m n ≠ 0 := by
  intro h
  have h₀ := congrArg (fun p => coeff p 0) h
  simp [cube] at h₀
  have hu := hw.resolve_left (not_ne_iff.mpr h₀)
  have h₁ := congrArg (fun p => coeff p 1) h
  have hp : (20:K) ≠ 0 := by
    rw [← Nat.cast_ofNat]; exact Good.natCast_nonzero (by decide) (by decide)
  simp only [cube,coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_zero] at h₁
  simp [h₀,hp,hu] at h₁

theorem power_factor (m : ℕ) (a : K) :
    D (L a^m) = L a^(m-1)*(C (m:K)*C a*X) := by
  rw [GD.radial,derivative_pow,show derivative (L a) = C a by simp [Good.linear],map_natCast]
  ring

set_option maxHeartbeats 900000 in
theorem signal_factor (hm : 0 < m) (hn : 0 < n) (w u a b : K) :
    signal w u (bin m n a b) = bin (m-1) (n-1) a b*cube w u a b m n := by
  have hr : D (bin m n a b) = D (L a^m)*L b^n+L a^m*D (L b^n) := by
    rw [bin,GD.radial,derivative_mul,GD.radial,GD.radial]; ring
  rw [power_factor m,power_factor n] at hr
  rw [signal,beam,hr,bin,bin,show L a^m = L a^(m-1)*L a by rw [← pow_succ,Nat.sub_add_cancel hm],
    show L b^n = L b^(n-1)*L b by rw [← pow_succ,Nat.sub_add_cancel hn]]
  simp only [cube,Good.linear,map_add,map_mul,map_sub,map_one,map_natCast,map_ofNat]
  ring

theorem Mark.factor (h : Mark K m n a b) (w u : K) :
    signal w u (bin m n a b) = bin (m-1) (n-1) a b*cube w u a b m n :=
  signal_factor (by cases h <;> decide) (by cases h <;> decide) w u a b

theorem signal_small [CharP K 31] (hw : w ≠ 0 ∨ u ≠ 0) :
    signal w u 1 ≠ 0 ∧ (signal w u 1).natDegree ≤ 3 := by
  have hh := signal_factor (m := 1) (n := 1) (by decide) (by decide) w u 0 0
  simp [bin,Good.linear] at hh
  rw [hh]
  exact ⟨cube_ne hw _ _ _ _,cube_bound ..⟩

end J2.Pair400
