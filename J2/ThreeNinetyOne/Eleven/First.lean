module

public import J2.ThreeNinetyOne.Eleven.Resonance

/-! # The first centered displacement and its two coefficients -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q R A B : Plane K} {J β δ z u v : K} {i j n m : ℕ}
    {f g a b p q t s : K[X]}

def wr (f g a b : K[X]) := 4*f*b-5*a*g

namespace System
variable (h : System f g a b p q t s β z J)
include h

theorem fn : f.eval 0 ≠ 0 := h.fe ▸ pow_ne_zero 4 h.nz

theorem first_op : op 8 6 f (wr f g a b) = 8*C J*X^49*a := by
  have ht := h.top
  have hu := h.first
  norm_num [op,wr,pair,GD.theta,GD.radial,derivative_mul] at ht hu ⊢
  linear_combination -8*a*ht-4*f*hu

theorem first_size : (wr f g a b).natDegree ≤ 50 := by
  apply (natDegree_sub_le _ _).trans
  have hf := h.df
  have hg := h.dg
  have ha := h.da
  have hb := h.db
  apply max_le
  · refine natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans ?_) hb)
    norm_num; exact hf
  · refine natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans ?_) hg)
    norm_num; exact ha

theorem first_form [CharZero K] :
    ∃ d u v : K, wr f g a b = X^6*(C d*f^2)+X^49*(C u+C v*X) := by
  have hd : X^49 ∣ op 8 6 f (wr f g a b) := by
    rw [h.first_op]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  obtain ⟨d,W,hW⟩ := resonant hd h.fn (s:=f^2) (by rw [eval_pow]; exact pow_ne_zero _ h.fn)
    (by rw [op_square]; exact dvd_zero _)
  have he : (X^49*W).natDegree ≤ 50 := by
    rw [← hW]
    refine (natDegree_sub_le _ _).trans (max_le h.first_size (natDegree_mul_le.trans ?_))
    have hh := natDegree_C_mul_le d (f^2)
    rw [natDegree_pow] at hh
    rw [natDegree_X_pow]
    have hf := h.df
    omega
  have hw : W.natDegree < 2 := by
    by_cases hn : W = 0
    · simp [hn]
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hn,natDegree_X_pow] at he; omega
  refine ⟨d,W.coeff 0,W.coeff 1,?_⟩
  have hw' : W = C (W.coeff 0)+C (W.coeff 1)*X := by
    simpa [Finset.sum_range_succ] using W.as_sum_range_C_mul_X_pow' hw
  rw [← hw']
  linear_combination hW
end System

def drift (E i : ℕ) (u v : K) (f : K[X]) :=
  8*(C u+C v*X)*GD.radial f +
    ((i:K[X])*(5*C u+4*C v*X)-8*(E:K[X])*(C u+C v*X))*f

theorem System.moves [CharZero K] (h : System f g a b p q t s β z J) :
    ∃ u v d : K, 43*β*u = -1 ∧ a = drift 24 4 u v f ∧
      b-C d*X^6*f = drift 30 5 u v g := by
  obtain ⟨r,l,k,hw⟩ := h.first_form
  obtain ⟨u,rfl⟩ : ∃ u : K, l = 8*J*u :=
    ⟨l/(8*J),(mul_div_cancel₀ _ (mul_ne_zero (by norm_num) h.jn)).symm⟩
  obtain ⟨v,rfl⟩ : ∃ v : K, k = 8*J*v :=
    ⟨k/(8*J),(mul_div_cancel₀ _ (mul_ne_zero (by norm_num) h.jn)).symm⟩
  obtain ⟨d,rfl⟩ : ∃ d : K, r = 4*d := ⟨r/4,(mul_div_cancel₀ _ (by norm_num)).symm⟩
  have ha : a = drift 24 4 u v f := by
    have ht := h.first_op
    rw [hw] at ht
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (8:K[X]) ≠ 0)
      (C_ne_zero.mpr h.jn)) (pow_ne_zero 49 X_ne_zero))
    norm_num [op,GD.theta,drift,GD.radial,derivative_mul,derivative_pow,map_ofNat] at ht
    norm_num only [drift,GD.radial]
    linear_combination -ht
  have hu : 43*β*u = -1 := by
    have hh := h.ae
    rw [ha] at hh
    norm_num [drift,GD.radial,h.fe] at hh
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:K) ≠ 0) (pow_ne_zero 3 h.nz))
    linear_combination -hh
  refine ⟨u,v,d,hu,ha,?_⟩
  have ht := h.top
  have hf : f ≠ 0 := fun hz => h.fn (by rw [hz,eval_zero])
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:K[X]) ≠ 0) hf)
  rw [ha] at hw
  norm_num [GD.theta,wr,drift,map_ofNat] at hw ht
  norm_num only [drift]
  linear_combination hw+8*(C u+C v*X)*ht

end J2.ThreeNinetyOne.Eleven
