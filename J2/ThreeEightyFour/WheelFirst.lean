module

public import J2.ThreeEightyFour.WheelApprox
public import J2.ThreeEightyFour.WheelExact
import J2.FivePair.Move
import J2.Split360.Horizon
import J2.Crossing.PowerColumn
import J2.Coefficients.Cone

/-! # The displaced first row on the four outer branches -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Wheel
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem move_one (P : Plane K) (z a : K) :
    coeffX (move z a P) 1 = (coeffX P 1).comp (X+C z) +
      C a * derivative ((border P).comp (X+C z)) := by
  rw [← border_center,← coeffX_center]
  exact FivePair.move_one _ _

omit [CharZero K] [IsAlgClosed K] in
theorem outer_dvd (ht : Tie (move z a P) (move z a Q) 3 4 3 7 4) :
    (X-C z)^8 ∣ coeffX P 1 := by
  have hh := Split360.orders (i := 1) (l := 9) ht.first (by decide)
  have hg := Split360.orders (i := 0) (l := 9) ht.first (by decide)
  rw [coeffX_zero,show move z a P = FivePair.move a (center z P) from rfl,
    FivePair.move_border,border_center] at hg
  rw [move_one] at hh
  have hd : X^8 ∣ C a * derivative ((border P).comp (X+C z)) :=
    dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd hg) _
  obtain ⟨R,hr⟩ := (dvd_add_left hd).mp ((pow_dvd_pow _ (by decide : 8 ≤ 9)).trans hh)
  have he := congrArg (fun p : K[X] => p.comp (X-C z)) hr
  change (_ : K[X]).comp _ = (_ : K[X]).comp _ at he
  rw [comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,comp_X,mul_comp,pow_comp,X_comp] at he
  exact ⟨_,he⟩

omit [CharZero K] [IsAlgClosed K] in
theorem contract_row (hg : Grid P 5 4 (-270)) (hp : X^15 ∣ coeffX P 1) :
    ∃ G : K[X], coeffX P 1 = X^15*expand K 4 G := by
  obtain ⟨T,hT⟩ := hp
  refine ⟨contract 4 T,hT.trans (congrArg (X^15*·) (expand_contract_of_support (by decide : 0 < 4) ?_))⟩
  intro i hi
  have hn : (coeffX P 1).coeff (i+15) ≠ 0 := by rwa [hT,coeff_X_pow_mul]
  rw [coeffX_coeff] at hn
  have hx := hg _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [idx_left,idx_right] at hx
  norm_num at hx
  omega

omit [IsAlgClosed K] in
theorem quartic_row (h : (coeffX P 1).natDegree ≤ 54) (hz : z ≠ 0)
    (hh : (X-C z)^8 ∣ coeffX P 1) (he : coeffX P 1 = X^15*expand K 4 f) :
    ∃ s u : K, coeffX P 1 = X^15*quartic (z^4)^8*(C s+C u*X^4) := by
  by_cases hn : f = 0
  · exact ⟨0,0,by simp [he,hn]⟩
  have hx := pow_ne_zero 15 (X_ne_zero (R := K))
  have hu : expand K 4 f ≠ 0 := (map_ne_zero_iff _ (expand_injective (by decide : 0 < 4))).mpr hn
  rw [he,natDegree_mul hx hu,natDegree_X_pow,natDegree_expand] at h
  rw [he,← le_rootMultiplicity_iff (mul_ne_zero hx hu),rootMultiplicity_mul (mul_ne_zero hx hu),
    rootMultiplicity_eq_zero (show ¬ (X^15).IsRoot z by simpa [IsRoot] using hz),
    zero_add,expand_eq_comp_X_pow,order_comp_pow hn hz (by decide)] at hh
  obtain ⟨R,hR⟩ := (le_rootMultiplicity_iff hn).mp hh
  have hr : R ≠ 0 := fun e => hn (by simp [hR,e])
  rw [hR,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hr,
    natDegree_pow,natDegree_X_sub_C] at h
  refine ⟨R.coeff 0,R.coeff 1,?_⟩
  rw [he,hR]
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one (by omega : R.natDegree ≤ 1)]
  rw [map_mul,map_pow,map_sub,expand_X,expand_C,map_add,map_mul,expand_C,expand_X,
    expand_C,add_comm,mul_assoc]
  rfl

theorem Stage.first_row (h : Stage P Q f L J) (hz : z ≠ 0)
    (ht : Tie (move z a P) (move z a Q) 3 4 3 7 4) :
    ∃ s u : K, coeffX P 1 = X^15*quartic (z^4)^8*(C s+C u*X^4) := by
  obtain ⟨H,T,hi⟩ := h.inner.2
  have hp := Split360.orders (i := 1) (l := 15) hi.tie.first (by decide)
  obtain ⟨G,hG⟩ := contract_row h.gridP hp
  exact quartic_row (h.heightP.coeffX_le (by decide) (by decide)) hz (outer_dvd ht) hG

end J2.ThreeEightyFour.Wheel
