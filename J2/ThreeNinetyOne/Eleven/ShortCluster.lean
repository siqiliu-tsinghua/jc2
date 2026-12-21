module

public import J2.ThreeNinetyOne.Eleven.ShortResidue
import J2.LogBlock.Mass

/-! # A normalized local logarithmic derivative -/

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

def cut (r s : K[X]) := 5*s*derivative r-4*r*derivative s

theorem times_X (r s : K[X]) : X*cut r s = theta 5 4 r s := by
  rw [theta_eq]
  norm_num [cut]

theorem cut_lt (hn : r.natDegree+t.natDegree = n+1) : (cut r t).natDegree < n+1 := by
  apply Nat.lt_succ_of_le
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [← coeff_X_mul,times_X]
  exact coeff_eq_zero_of_natDegree_lt ((theta_le _ _ _ _).trans_lt (by omega))

theorem cut_weight (hr : r.Monic) (ht : t.Monic) (hn : r.natDegree+t.natDegree = n+1) :
    (cut r t).coeff n = 5*r.natDegree-4*t.natDegree := by
  rw [← coeff_X_mul,times_X,← hn,theta_top,hr.leadingCoeff,ht.leadingCoeff]
  norm_num

theorem quotient (ha : a ≠ 0) (he : theta 5 4 (r*f) (t*g) = C a*X^49) :
    r*t ∣ C a⁻¹*cut r t*(f*g)-X^48 := by
  have hh : cut r t*(f*g)+r*t*cut f g = C a*X^48 := by
    apply mul_left_cancel₀ (X_ne_zero (R:=K))
    rw [show X*(C a*X^48) = C a*X^49 by ring,← he,← times_X]
    simp only [cut,derivative_mul]
    ring
  refine ⟨-(C a⁻¹*cut f g),?_⟩
  have ht : C a⁻¹*(C a*X^48) = X^48 := by
    rw [← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul]
  linear_combination C a⁻¹*hh + ht

/-- Read the equation near one residual root. The normalized numerator
is already of degree strictly less than the multiplicity of this root. -/
theorem cluster [IsAlgClosed K] (ha : a ≠ 0) (he : theta 5 4 (r*f) (t*g) = C a*X^49)
    (hr : RedPoly O r ((X-C T)^i)) (ht : RedPoly O t ((X-C T)^j))
    (hf : RedPoly O f F) (hg : RedPoly O g G) (hu : F.eval T ≠ 0) (hv : G.eval T ≠ 0)
    (hi : r.natDegree = i) (hj : t.natDegree = j) (hn : i+j = n+1) :
    ∃ H, RedPoly O (C a⁻¹*cut r t) H ∧ (X-C T)^(n+1) ∣ H*(F*G)-X^48 := by
  have h := hr.mul ht
  rw [← pow_add,hn] at h
  apply integral h (hf.mul hg) ((RedPoly.var O).pow _) _ (pow_ne_zero _ (X_sub_C_ne_zero T))
    _ (quotient ha he)
  · apply IsCoprime.pow_left
    apply IsCoprime.symm
    exact LogBlock.coprime_linear (by rw [eval_mul]; exact mul_ne_zero hu hv)
  rw [natDegree_pow,natDegree_X_sub_C,mul_one]
  exact (natDegree_C_mul_le ..).trans_lt (cut_lt (by rw [hi,hj,hn]))

theorem at_root [IsAlgClosed K] (ha : a ≠ 0) (he : theta 5 4 f g = C a*X^49)
    (hf : RedPoly O f ((X-C T)^i*F)) (hg : RedPoly O g ((X-C T)^j*G))
    (hu : F.eval T ≠ 0) (hv : G.eval T ≠ 0) (hn : i+j = n+1) :
    ∃ H w, RedPoly O w H ∧ w.natDegree ≤ n ∧ a*w.coeff n = 5*i-4*j ∧
      (X-C T)^(n+1) ∣ H*(F*G)-X^48 := by
  have hh {P : Polynomial (ResidueField O)} (hp : P.eval T ≠ 0) (i : ℕ) :
      (X-C T)^i*P ≠ 0 := mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero T))
        (fun h => hp (by rw [h,eval_zero]))
  obtain ⟨r,r₁,rfl,rm,ri,hr,hr₁⟩ := isolate hf (hh hu _) rfl
  obtain ⟨s,s₁,rfl,sm,sj,hs,hs₁⟩ := isolate hg (hh hv _) rfl
  have hq : r.natDegree+s.natDegree = n+1 := by rw [ri,sj,hn]
  obtain ⟨H,hH,hd⟩ := cluster ha he hr hs hr₁ hs₁ hu hv ri sj hn
  refine ⟨H,_,hH,(natDegree_C_mul_le ..).trans (Nat.le_of_lt_succ (cut_lt hq)),?_,hd⟩
  rw [coeff_C_mul,← mul_assoc,mul_inv_cancel₀ ha,one_mul,cut_weight rm sm hq,ri,sj]

end Local

end Short

end J2.ThreeNinetyOne.Eleven
