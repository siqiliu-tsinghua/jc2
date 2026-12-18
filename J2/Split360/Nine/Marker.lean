module

public import J2.Pivot.Product
public import J2.Residue.Finite

/-! # The resultant of the two vertical derivatives -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial
open scoped Classical

open Pivot Pivot.Point
variable {K E : Type*} [Field K] [Field E] {P Q U V : Plane K} {a b z J : K}
    {f g : K[X]} {m n i j k l : ℕ} {h : Point K E}

def marker (P Q : Plane K) := resultant (derivative (bundle P)) (derivative (bundle Q)) 35 59

variable [CharZero K]

theorem degree_at (j : K →+* E) (u : E) (hp : Bound (axis 1) P (↑(36:ℕ)))
    (hn : (slice P 36).eval₂ j u ≠ 0) :
    (derivative (fiber j u P)).natDegree = 35 ∧
    (derivative (fiber j u P)).leadingCoeff = (slice P 36).eval₂ j u*j 36 := by
  have hu : j 36 ≠ 0 := (_root_.map_ne_zero j).mpr (by norm_num)
  have ht : (derivative (fiber j u P)).coeff 35 = (slice P 36).eval₂ j u*j 36 := by
    rw [coeff_derivative,fiber_coeff,map_ofNat]; norm_num
  have hd := natDegree_eq_of_le_of_coeff_ne_zero
    ((natDegree_derivative_le _).trans (Nat.sub_le_iff_le_add.mpr
      (fiber_degree hp j u))) (ht.trans_ne (mul_ne_zero hn hu))
  exact ⟨hd,by rw [leadingCoeff,hd,ht]⟩

theorem product_at [IsAlgClosed E] (j : K →+* E) (u : E)
    (hp : Bound (axis 1) P (↑(36:ℕ))) (hq : Bound (axis 1) Q (↑(60:ℕ)))
    (hn : (slice P 36).eval₂ j u ≠ 0) :
    (marker P Q).eval₂ j u =
      ((slice P 36).eval₂ j u*j 36)^59*
      (((derivative (fiber j u P)).roots.map (derivative (fiber j u Q)).eval).prod) := by
  obtain ⟨hd,hl⟩ := degree_at j u hp hn
  have hu : (derivative (fiber j u Q)).natDegree ≤ 59 :=
    (natDegree_derivative_le _).trans (Nat.sub_le_iff_le_add.mpr (fiber_degree hq j u))
  change eval₂RingHom j u (marker P Q) = _
  rw [marker,← resultant_map_map,← derivative_map,← derivative_map,bundle_map,bundle_map]
  conv_lhs => rw [← hd]
  rw [resultant_eq_prod_eval _ _ _ hu (IsAlgClosed.splits _),hl]

theorem marker_regular [IsAlgClosed K] (z : K) (hw : Keller P Q)
    (hp : Bound (axis 1) P (↑(36:ℕ))) (hq : Bound (axis 1) Q (↑(60:ℕ)))
    (hn : (slice P 36).eval z ≠ 0) : (marker P Q).eval z ≠ 0 := by
  let j : K →+* K := RingHom.id K
  have hz : (slice P 36).eval₂ j z ≠ 0 := hn
  change (marker P Q).eval₂ j z ≠ 0
  rw [product_at j z hp hq hz]
  refine mul_ne_zero (pow_ne_zero _ (mul_ne_zero hz ((_root_.map_ne_zero j).mpr
    (by norm_num)))) (Multiset.prod_ne_zero ?_)
  intro h₀
  obtain ⟨t,ht,ht'⟩ := Multiset.mem_map.mp h₀
  have hu := isRoot_of_mem_roots ht
  change (derivative (fiber j z P)).eval t = 0 at hu
  obtain ⟨a,ha,he⟩ := hw
  have ht₀ := congrArg (eval t) (congrArg (fiber j z) he)
  rw [jac,map_sub,map_mul,map_mul,fiber_dy,fiber_dy,fiber_C,eval_sub,eval_mul,eval_mul,
    ht',hu,zero_mul,mul_zero,sub_zero,eval_C] at ht₀
  exact ha ht₀.symm

theorem marker_value [IsAlgClosed E] (h : Point K E) (u : E)
    (hp : Bound (axis 1) P (↑(36:ℕ))) (hq : Bound (axis 1) Q (↑(60:ℕ)))
    (hn : (slice P 36).eval₂ h.ι u ≠ 0) :
    h.ν ((marker P Q).eval₂ h.ι u) = h.ν ((slice P 36).eval₂ h.ι u)^59*h.cross u P Q := by
  rw [product_at h.ι u hp hq hn,map_mul,map_pow,map_mul,h.constant (by norm_num : (36:K) ≠ 0),
    mul_one,map_multiset_prod,Multiset.map_map]
  rfl

omit [CharZero K] in
theorem translated (h : Point K E) (u : E) (z : K) (P : Plane K) :
    fiber h.ι (u+h.ι z) P = fiber h.ι u (translateX z P) := by
  ext i
  rw [fiber_coeff,fiber_coeff,slice_translateX,eval₂_comp,eval₂_add,eval₂_X,eval₂_C]

end J2.Split360.Nine
