module

public import J2.ThreeNinetyOne.Eleven.Evaluate
public import J2.Light.Lift
public import J2.Residue.Division

/-! # Finite inversion of the light arc -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open MvPolynomial Residue Five357 TwoTen.Ten

variable {K : Type*} [Field K]
    {P Q R A B : Plane K} {J β δ z : K} {r E : ℕ} {U V W : Plane K} {n : ℕ} {t : Polynomial K}

def reduceX (K : Type*) [Field K] (n : ℕ) :=
  Ideal.Quotient.mkₐ K (Ideal.span {x K^n})

theorem reduce_zero : reduceX K n P = 0 ↔ x K^n ∣ P := by
  rw [reduceX,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]

theorem reduce_eq : reduceX K n P = reduceX K n Q ↔ x K^n ∣ P-Q := by
  rw [← reduce_zero,map_sub,sub_eq_zero]

theorem reduce_pow (n : ℕ) : (reduceX K n (x K))^n = 0 := by
  rw [← map_pow,reduce_zero]

theorem improve (h : x K^6 ∣ 1-U*V) (n : ℕ) :
    ∃ W, x K^n ∣ 1-U*W ∧ x K^6 ∣ W-V := by
  induction n with
  | zero => exact ⟨V,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨W,hW,_⟩ := ih
    refine ⟨V+W*(1-U*V),?_,by simpa using dvd_mul_of_dvd_right h W⟩
    rw [show 1-U*(V+W*(1-U*V)) = (1-U*W)*(1-U*V) by ring,pow_succ]
    exact mul_dvd_mul hW ((dvd_pow_self _ (by decide : (6:ℕ) ≠ 0)).trans h)

open Polynomial hiding C X in
theorem arc_pair (ht : t.eval 0 ≠ 0) (δ : K) :
    ∃ u s : Polynomial K, let D := u*(u-Polynomial.C δ*Polynomial.X)
                  Polynomial.X^6 ∣ 1-D*s ∧ Polynomial.X^6 ∣ u*s-t.comp (Polynomial.X*s) := by
  obtain ⟨s,_,hs⟩ := J2.Light.invert_arc (t*(t-Polynomial.C δ*Polynomial.X)) 6
  let p := t.comp (Polynomial.X*s)
  let q := p-Polynomial.C δ*(Polynomial.X*s)
  obtain ⟨u,v,hu⟩ := invert_unit (A:=q) (by simpa [q,p] using ht) 6
  simp only [mul_comp,sub_comp,C_comp,X_comp] at hs
  change Polynomial.X^6 ∣ s-p*q at hs
  have h₁ : Polynomial.X^6 ∣ u*s-p := by
    obtain ⟨k,hk⟩ := hs
    exact ⟨u*k-p*v,by linear_combination u*hk-p*hu⟩
  refine ⟨u,s,?_,h₁⟩
  obtain ⟨k,hk⟩ := h₁
  refine ⟨v-u*k,?_⟩
  unfold q at hu
  linear_combination hu-u*hk

open Polynomial hiding C X in
theorem lift_arc_pair {u s : Polynomial K}
    (h₁ : Polynomial.X^6 ∣ 1-u*(u-Polynomial.C δ*Polynomial.X)*s)
    (h₂ : Polynomial.X^6 ∣ u*s-t.comp (Polynomial.X*s)) (n : ℕ) :
    ∃ W : Plane K, let V := along u+x K^6*y K
      x K^n ∣ 1-(V*(V-C δ*x K))*W ∧
      x K^6 ∣ V*W-Polynomial.aeval (x K*W) t := by
  let V := along u+x K^6*y K
  have hv : reduceX K 6 V = reduceX K 6 (along u) := by
    simp [V,reduce_pow]
  have hu : x K^6 ∣ 1-(V*(V-C δ*x K))*along s := by
    have hh := map_dvd along h₁
    simp only [map_pow,along_X,map_sub,map_one,map_mul,along_C] at hh
    rw [← reduce_zero,map_sub,map_one,map_mul,map_mul,map_sub,hv,← map_sub,← map_mul,
      ← map_mul,← map_one (reduceX K 6),← map_sub,reduce_zero]
    exact hh
  obtain ⟨W,hW,hw⟩ := improve hu n
  refine ⟨W,hW,?_⟩
  have hh := map_dvd along h₂
  simp only [map_pow,along_X,map_sub,map_mul] at hh
  have he : along (t.comp (Polynomial.X*s)) = Polynomial.aeval (x K*along s) t := by
    simp only [along,Polynomial.aeval_comp,map_mul,Polynomial.aeval_X]
  rw [he,← reduce_eq] at hh
  rw [← reduce_eq] at hw ⊢
  rw [map_mul,hv,hw,← map_mul,hh]
  simp only [← Polynomial.aeval_algHom_apply,map_mul,hw]

open Polynomial hiding C X in
theorem arc_units (ht : t.eval 0 ≠ 0) (δ : K) (n : ℕ) :
    ∃ u : Polynomial K, ∃ W : Plane K, let V := along u+x K^6*y K
      x K^n ∣ 1-(V*(V-C δ*x K))*W ∧
      x K^6 ∣ V*W-Polynomial.aeval (x K*W) t := by
  obtain ⟨u,s,h₁,h₂⟩ := arc_pair ht δ
  exact ⟨u,lift_arc_pair h₁ h₂ n⟩

end J2.ThreeNinetyOne.Eleven
