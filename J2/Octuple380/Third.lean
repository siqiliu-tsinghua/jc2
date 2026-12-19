module

public import J2.Octuple380.Division

/-! # Three coefficients of the last row with the same free scalar -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Polynomial IntegralAxis

variable {K : Type*} [Field K] {a b c d u v w k t J : K}
    {A B D H I L V W M N Z U S E R P Q f g T : K[X]} {i j n m : ℕ}

open GD
local notation "δ" => GD.radial

def lastRow (f P B W : K[X]) (a b : K) :=
  2*(δ f*P)-f*(δ P+16*P)-f*(2*C a+C b^2*X)+4*C b*(X^2*B)-
    X^3*C (3*B.coeff 0^2-2*W.coeff 0)

theorem Reverse.last (h : Reverse f g U B W S V a b J) (hp : Agree 4 S (f*P)) :
    X^4 ∣ lastRow f P B W a b := by
  have he : Agree 4 (back f B W a b) (3*δ f*(f*P)-f*δ (f*P)-16*f*(f*P)) := by
    rw [← h.second]
    exact (((Agree.refl _).mul hp).sub ((Agree.refl _).mul hp.radial)).sub
      ((Agree.refl _).mul hp)
  have hz : X ∣ 3*B^2-2*f*W-f*C (3*B.coeff 0^2-2*W.coeff 0) := by
    rw [X_dvd_iff]
    simp [pow_two,h.f0]
  have hh := mul_dvd_mul (dvd_refl (X^3)) hz
  rw [← pow_succ] at hh
  rw [← xpow_cancel (unit_zero h.f0)]
  convert dvd_add he.symm hh using 1
  simp only [lastRow,back,GD.radial,derivative_mul]
  ring

def rowOne (b p : K) := b^2+17*p
def rowTwo (x b p q e : K) := x*(b^2+15*p)+18*q-4*b*e
def rowThree (x y b p q r e l : K) :=
  3*(y*(b^2+13*p)+16*x*q+19*r-4*b*l)+7*e^2

theorem read2 (P Q : K[X]) : (P*Q).coeff 2 =
    P.coeff 0*Q.coeff 2+P.coeff 1*Q.coeff 1+P.coeff 2*Q.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i*Q.coeff j)]
  norm_num [Finset.sum_range_succ]

theorem read3 (P Q : K[X]) : (P*Q).coeff 3 =
    P.coeff 0*Q.coeff 3+P.coeff 1*Q.coeff 2+P.coeff 2*Q.coeff 1+P.coeff 3*Q.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i*Q.coeff j)]
  norm_num [Finset.sum_range_succ]

theorem Reverse.shared (h : Reverse f g U B W S V a b J) (hp : Agree 4 S (f*P)) :
    ∃ t : K,
      f.coeff 1*t = rowOne b (P.coeff 1) ∧
      2*f.coeff 2*t = rowTwo (f.coeff 1) b (P.coeff 1) (P.coeff 2) (B.coeff 0) ∧
      9*f.coeff 3*t = rowThree (f.coeff 1) (f.coeff 2) b
        (P.coeff 1) (P.coeff 2) (P.coeff 3) (B.coeff 0) (B.coeff 1) := by
  have ht := X_pow_dvd_iff.mp (h.last hp)
  have h₀ := ht 0 (by decide)
  have h₁ := ht 1 (by decide)
  have h₂ := ht 2 (by decide)
  have h₃ := ht 3 (by decide)
  have hs (b : K) (i : ℕ) : (C b^2).coeff i = if i = 0 then b^2 else 0 := by
    rw [← map_pow,coeff_C]
  norm_num [lastRow,mul_assoc,coeff_ofNat_mul,read0,read1,read2,read3,radial_coeff,
    h.f0,coeff_X_pow,coeff_X,hs] at h₀ h₁ h₂ h₃
  refine ⟨2*P.coeff 0,?_,?_,?_⟩
  · unfold rowOne
    linear_combination h₁-f.coeff 1*h₀
  · unfold rowTwo
    linear_combination h₂-f.coeff 2*h₀
  unfold rowThree
  linear_combination 3*h₃-3*f.coeff 3*h₀-2*h.square

end J2.Octuple380
