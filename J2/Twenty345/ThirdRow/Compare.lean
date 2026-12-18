module

public import J2.Twenty345.ThirdRow.Sparse

/-! # Reading two high coefficients of the stationary primitive -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.ThirdRow
open Polynomial GD Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {f F p W L : K[X]}
  {a b z J s α A : K} {P Q R : Plane K} {i j k n : ℕ}
variable {U : K[X]} {c : K}

omit [CharZero K] in
theorem high_correction (b c : K) (hu : U.natDegree ≤ 4) :
    (2*correction 2 5 (column b c) U).coeff 38 = 10*(3*b+c)*U.coeff 4 ∧
    (2*correction 2 5 (column b c) U).coeff 33 = 10*(15*b^2+12*b*c+c^2)*U.coeff 4 := by
  have he : 2*correction 2 5 (column b c) U =
      11*((column b c)^2*derivative U)-derivative ((column b c)^2*U) := by
    norm_num [correction,derivative_pow,derivative_mul,map_ofNat]
    ring
  obtain ⟨W,hw,hs⟩ := high_square b c
  have hW (n : ℕ) (hn : 30 ≤ n) : (W*U).coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le).trans_lt (by omega))
  have hW' (n : ℕ) (hn : 30 ≤ n) : (W*derivative U).coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le).trans_lt (by
      have := natDegree_derivative_le U;omega))
  have hi : U.coeff 9 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [he,hs]
  simp only [coeff_sub,coeff_ofNat_mul,coeff_derivative,add_mul,mul_assoc,coeff_add,coeff_C_mul,
    coeff_X_pow_mul']
  norm_num [hW,hW',hi]
  constructor <;> ring

theorem degree (hd : p.natDegree ≤ 38)
    (he : correction 2 5 (column b c) U =
      9*C J*(50*p-C A*pole (quintic b) (quintic c))) : U.natDegree ≤ 4 := by
  obtain ⟨W,hw,hv⟩ := high_pole b c
  have hh : (9*C J*(50*p-C A*pole (quintic b) (quintic c))).natDegree < 2*(column b c).natDegree := by
    rw [column_degree,hv]
    compute_degree; omega
  have hf : column b c ≠ 0 := ne_zero_of_natDegree_gt (by rw [column_degree]; decide : 0 < (column b c).natDegree)
  have := correction_degree hf (by decide) he.symm hh
  rw [column_degree] at this
  omega

end J2.Twenty345.ThirdRow
