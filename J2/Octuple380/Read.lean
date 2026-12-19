module

public import J2.Octuple380.Probe

/-! # The central weight bound in the three-row coordinates -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Residue Poles
open scoped Classical

open IntegralAxis TwoRoots IntegralThree MvPolynomial
variable {K : Type*} [Field K] {P Q H U V F G T W S : Plane K}
    {f g A B R : Polynomial K} {z a b c d u v w J e : K} {i j m n k l : ℕ}

open Cover

theorem pair (hv : border V = Polynomial.C 1)
    (h₁ : V = 1-x K^2*curve d u e W)
    (h₂ : x K^5*T+C b*x K^4*V+C a*x K^2*V^2 = W*V^3) :
    let t := (X₀ K)⁻¹^2*embed K V
    let Z := (X₀ K)⁻¹*embed K T
    t + atPair (base K) t (embed K W) (curve d u e (y K)) = (X₀ K)⁻¹^2 ∧
    t^(-(3:ℤ)) * atPair (base K) t Z (line a b) = embed K W := by
  intro t Z
  have hx := sx_ne K
  have hw := (OnAxis.poly V).ne (by rw [hv]; simp)
  constructor
  · have hc : atPair (base K) t (embed K W) (curve d u e (y K)) = embed K (curve d u e W) := by
      simp only [curve,map_mul,map_add,map_pow,map_sub,at_C,at_y]
      rfl
    rw [hc]
    unfold t X₀
    rw [h₁,map_sub,map_one,map_mul,map_pow]
    field_simp
    ring
  have hh := congrArg (embed K) h₂
  have ec (v : K) : embed K (C v) = base K v := rfl
  simp only [map_mul,map_pow,map_add,ec] at hh
  rw [line,map_add,map_add,at_y,map_mul,map_mul,at_C,at_C,map_pow,at_x,zpow_neg,
    show t^(3:ℤ) = t^3 by rfl]
  unfold t Z X₀
  field_simp
  linear_combination hh

theorem read (hp : Bound (dir 1 1) P 57) (hg : Grid P 1 2 57)
    (he : Bound side (openChart d u e 57 P) 3)
    (hv : border V = Polynomial.C 1)
    (h₁ : V = 1-x K^2*curve d u e W)
    (h₂ : x K^5*T+C b*x K^4*V+C a*x K^2*V^2 = W*V^3)
    (hs : subst (x K) (x K*W) P = x K^54*S) :
    embed K (x K)^(9:ℤ)*readRat (dir 2 1) (layer a b 3 (openChart d u e 57 P))
      (embed K V) (embed K T) = embed K (V^3*S) := by
  obtain ⟨h₃,h₄⟩ := pair hv h₁ h₂
  let t := (X₀ K)⁻¹^2*embed K V
  have hx := sx_ne K
  have hw := (OnAxis.poly V).ne (by rw [hv]; simp)
  have ht : t ≠ 0 := mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hx)) hw
  have ha : embed K (x K)^(-(2:ℤ)) = (X₀ K)⁻¹^2 := by rw [zpow_neg,inv_pow]; rfl
  have hf := chart_at hp (p := 2) hg (by decide) (x K*W)
  rw [map_mul,inv_mul_cancel_left₀ hx] at hf
  rw [readRat,dir_zero,dir_one,ha,zpow_neg_one,layer,turn,Nat.cast_ofNat,at_subst,at_x,at_reindex he _ ht,
    show side 0 = -1 from rfl,show side 1 = 3 from rfl,neg_neg,zpow_one,h₄,
    openChart,at_subst,at_y,map_add,at_x,h₃,hf,hs,map_mul,map_pow,map_mul,map_pow,
    show t^(3:ℤ) = t^3 from rfl,show embed K (x K)^(9:ℤ) = embed K (x K)^9 from rfl]
  unfold t X₀
  simp only [inv_pow]
  field_simp

end J2.Octuple380
