module

public import J2.OneEighty.QuintInput
public import J2.Approx.Unit

/-! # Lifting the fourth root at all four finite points -/

@[expose] public section
noncomputable section
namespace J2.OneEighty.Quint
open Residue Approx

variable {K : Type*} [Field K] {P Q R S : Plane K} {f g : Polynomial K} {z d J : K} {γ q : ℕ}

open MvPolynomial in
theorem factor_bound (d : K) : Bound (inward 3 4) (factor d) (-((3:ℤ)*↑(3:ℕ))) :=
  (((bound_y _ _).pow 2).mul ((bound_y _ _).sub
    (((bound_x _ _).C_mul d).mono (by decide : inward 3 4 0 ≤ inward 3 4 1)))).mono (by decide)

open MvPolynomial in
theorem factor_level (d : K) : Level (dir 1 1) (factor d) 3 :=
  (((bound_y _ _).pow 2).mul ((bound_y _ _).sub
    (((bound_x _ _).C_mul d).mono (by decide : dir 1 1 0 ≤ dir 1 1 1)))).mono (by decide)

open Polynomial
namespace Data

variable (h : Data γ P Q R f J)
include h

theorem starts (d : K) : Starts ((factor d)^4*P) (4*8) := by
  have hh : Starts ((factor d)^4) 12 := by
    constructor
    · rw [map_pow,border_factor]; simp
    · rw [map_pow,border_factor,← pow_mul,natTrailingDegree_X_pow]
  have hu : Starts P 20 := by
    refine ⟨h.first.trans_ne (pow_ne_zero _ h.monic.ne_zero),?_⟩
    rw [← row_order_zero,h.first,order_pow h.monic.ne_zero,h.root]
  exact hh.mul hu

variable [CharZero K] [IsAlgClosed K]

theorem weighted (d : K) :
    Bound (inward 3 4) ((factor d)^4*P) (-((3:ℤ)*↑(4*8:ℕ))) :=
  (((factor_bound d).pow 4).mul h.tie.first).mono (by decide)

theorem light (hz : z ≠ 0) (ho : f.rootMultiplicity z = 1)
    (hr : PowerRow 4 ((factor d)^4*P) q g) (hq : q < 7) : 3 ≤ g.rootMultiplicity z := by
  have hp : Starts (center z P) (4*1) := row_center_starts
    (h.first.trans_ne (pow_ne_zero _ h.monic.ne_zero)) (by
      rw [h.first,order_pow h.monic.ne_zero,ho])
  obtain ⟨U,path,hs,hb⟩ := GD.light_lower (E := 16) (F := 20) (c := 3)
    hp (by decide) (by decide) (h.centered z) h.jn (by decide +kernel)
  have := hr.order_unit (by decide) (by decide) path hs hb (by decide) (by
    rw [map_pow,border_factor,eval_pow,eval_pow,eval_X]
    exact pow_ne_zero _ (pow_ne_zero _ hz))
  omega

theorem lift (hl : Level (dir 1 1) P 32) (d : K) :
    ∃ S, border S = X^3*f ∧ Level (dir 1 1) S 11 ∧ x K^7 ∣ (factor d)^4*P-S^4 := by
  have hn : X^3*f ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) h.monic.ne_zero
  have hd : (X^3*f).natDegree = 11 := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) h.monic.ne_zero,natDegree_X_pow,h.degree]
  refine Approx.lift (by decide) hn hd (by rw [map_mul,map_pow,border_factor,h.first,mul_pow])
    ((((factor_level d).pow 4).mul hl).mono (by decide)) ?_
  intro q g hq hr _
  apply GD.dvd_of_orders (pow_ne_zero _ hn)
  intro z
  rw [order_pow hn,rootMultiplicity_mul hn]
  by_cases hz : z = 0
  · subst z
    have ht := hr.order_zero (a := 3) (b := 4) (by decide) (by decide) (h.starts d) (h.weighted d) (by decide)
    rw [h.root,row_order_zero,natTrailingDegree_X_pow,row_order_zero]
    omega
  rw [rootMultiplicity_eq_zero (by simp [IsRoot,hz] : ¬ (X^3:Polynomial K).IsRoot z),zero_add]
  have := h.small z hz
  by_cases ho : f.rootMultiplicity z = 1
  · rw [ho]
    exact h.light hz ho hr hq
  omega

end Data
end J2.OneEighty.Quint
