module

public import J2.Seventeen.Quartic
public import J2.GD.Flux.Pad
public import J2.Residue.NextAmplitude

/-! # A primitive with a double pole at the seventeenfold root -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial GD

variable {K : Type*} [Field K] {P Q R : Plane K} {H f g s : K[X]} {u J : K}
    {m γ d i j k : ℕ}
variable {T U S : K[X]}

theorem Site.deep (a : Site P Q f g s u J) : X^31 ∣ coeffX P 1 := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [coeffX_coeff]
  by_contra hn
  have hs := a.p _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_inward,idx_left,idx_right] at hs
  omega

variable [CharZero K] [IsAlgClosed K]

section
variable (h : Marked 21 P Q H J)
    (a : Site P Q f g s u J)
include h a

theorem Marked.order : FirstOrder (X^12*H) (X^26*coeffX P 1) 2 := by
  intro z
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) h.monic.ne_zero)]
  by_cases hz : z = 0
  · subst z
    rw [h.root,row_order_zero,natTrailingDegree_X_pow,map_zero,sub_zero]
    obtain ⟨D,hD⟩ := a.deep
    exact ⟨D,by rw [hD]; ring⟩
  rw [rootMultiplicity_eq_zero (p := X^12) (by simp [IsRoot,hz]),zero_add]
  have hn : border P ≠ 0 := h.first ▸ pow_ne_zero _ h.monic.ne_zero
  have hr : (border P).rootMultiplicity z = 2*H.rootMultiplicity z := by
    rw [h.first,order_pow h.monic.ne_zero]
  rw [← hr,mul_left_comm]
  apply dvd_mul_of_dvd_right
  exact light_first hn (by decide : 0 < 2)
    (by rw [hr]; have := h.light z hz; omega : 2*(border P).rootMultiplicity z < 12)
    (F := 18) a.equation a.jn

theorem Marked.primitive :
    ∃ U, X^26*coeffX P 1 = correction 2 6 (X^12*H) U :=
  padded_primitive (a := 1) h.monic.ne_zero (by decide : 0 < 2)
    (by decide : 1 < 12) rfl (by decide : 28+1 = 12+18-1) h.first (h.order a) a.jn a.equation

def firstOp (T U : K[X]) :=
  T*(6*(T*GD.radial U)-GD.radial T*U-29*(T*U))

theorem Marked.first_row_le (b : Tail H T) (hl : (coeffX P 1).natDegree ≤ 39+d) :
    ∃ U, U.natDegree ≤ d ∧ coeffX P 1 = X^31*firstOp T U := by
  obtain ⟨U,he⟩ := h.primitive a
  have hm : (X^12*H).Monic := (monic_X.pow _).mul h.monic
  have hd : (X^12*H).natDegree = 33 := by
    rw [natDegree_mul (monic_X.pow _).ne_zero h.monic.ne_zero,natDegree_X_pow,h.degree]
  refine ⟨U,?_,?_⟩
  · by_contra! hgt
    have hu : U ≠ 0 := by intro hz; rw [hz,natDegree_zero] at hgt; contradiction
    obtain ⟨ht,ht'⟩ := theta_degree (m := 1) hm.ne_zero hu (n := 6) (by omega)
    have hf : -(X^27*coeffX P 1) = (X^12*H)*theta 1 6 (X^12*H) U := by
      rw [correction] at he
      rw [theta_eq]
      norm_num at he ⊢
      linear_combination -X*he
    have hv := congrArg natDegree hf
    rw [natDegree_neg,natDegree_mul hm.ne_zero ht,ht',hd] at hv
    have hh := natDegree_mul_le (p := (X^27:K[X])) (q := coeffX P 1)
    rw [natDegree_X_pow] at hh
    omega
  rw [correction,b.factor,← mul_assoc,← pow_add,derivative_mul,derivative_pow,derivative_X] at he
  norm_num [map_ofNat] at he
  apply mul_left_cancel₀ (pow_ne_zero 26 (X_ne_zero (R := K)))
  unfold firstOp GD.radial
  linear_combination he

end

variable (h : Column 21 γ P Q R H J) (a : Site P Q f g s u J)
include h a

theorem Column.order :
    FirstOrder (X^12*H) (X^26*coeffX P 1) 2 :=
  h.marked.order a

theorem Column.primitive :
    ∃ U, X^26*coeffX P 1 = correction 2 6 (X^12*H) U :=
  h.marked.primitive a

theorem Column.first_row (b : Tail H T) :
    ∃ U, U.natDegree ≤ 2 ∧ coeffX P 1 = X^31*firstOp T U :=
  h.marked.first_row_le a b
    (Residue.upper_below h.table.monic (by decide) (by decide))

end J2.Seventeen
