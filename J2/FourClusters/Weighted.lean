module

public import J2.FourClusters.Weight
public import J2.FourClusters.Curve

/-! # The first seven integral residue coefficients see only the centre of the test polynomial -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K]
    {P Q H R U V T W G A B D E : Plane K} {J u v w p q z a b l c : K}
    {f g L M : K[X]} {m n i j k N : ℕ}

variable {d e r s t : K}


theorem quiet_integral (h : Quiet R 6) (g : K[X]) (hi : i ≤ 6) :
    entry (along (X^19*expand K 4 g)*R) (4*i) 8 = 0 := by
  rw [map_mul,map_pow,along_X,mul_assoc]
  by_cases hl : 4*i < 19
  · exact entry_x_pow_mul hl _ _
  have h₁ : (slice R 8).coeff 1 = 0 := by
    rw [slice_coeff,← coeffX_coeff,h 1 (by decide) (by decide) (by decide),coeff_zero]
  have h₅ : (slice R 8).coeff 5 = 0 := by
    rw [slice_coeff,← coeffX_coeff,h 5 (by decide) (by decide) (by decide),coeff_zero]
  obtain ⟨j,hj⟩ : ∃ j, 4*i = j+19 := ⟨4*i-19,by omega⟩
  rw [hj,entry_pad,← slice_coeff,slice_along_mul,coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨m,n⟩ hmn
  have hmn' : m+n = j := Finset.mem_antidiagonal.mp hmn
  rw [coeff_expand (by decide : 0 < 4)]
  split
  · rcases show n = 1 ∨ n = 5 by omega with rfl|rfl
    · rw [h₁,mul_zero]
    rw [h₅,mul_zero]
  rw [zero_mul]

theorem down_horizontal (f : K[X]) (R : Plane K) (i : ℕ) :
    entry (along (expand K 4 f)*R) (4*i) 8 = (f*down R 8).coeff i := by
  rw [← down_coeff,down,down,slice_along_mul,mul_comm (expand K 4 f),
    contract_mul_expand (by decide : 4 ≠ 0),mul_comm]

theorem weighted [CharZero K] (h : Corner A (corrected A B p) u J)
    (ht : Piece A B U R 9 25) (hi : i ≤ 6)
    (hv : AtIndex A (scope f G*B) 9 25 (4*i) v) :
    v = (atCurve f G*down R 8).coeff i := by
  obtain ⟨g,W,hw⟩ := scope_linear G f
  obtain ⟨S,hs⟩ := testY ht
  have hq := h.quietY hs
  have hh := (horizontal ht (expand K 4 (atCurve f G))).plus
    (horizontal hs (X^19*expand K 4 g)) rfl
  obtain ⟨V,H,Z,T,hc,hp,hb⟩ := hh.data
  rw [map_mul,map_pow,along_X] at hb
  have he : Piece A (scope f G*B) U
      (along (expand K 4 (atCurve f G))*R+along (X^19*expand K 4 g)*S) 9 25 := by
    refine ⟨hh.monic,hh.low,V,H,Z,T+W*B,hc,hp,?_⟩
    rw [map_mul,map_pow,along_X]
    linear_combination hb+B*hw
  obtain ⟨D,E,hd,rfl⟩ := hv
  have heq := x_dvd_entry (hd.unique he ((normalize9 h.form.da hd).trans
    (normalize9 h.form.da ht).symm)) (by omega : 4*i < 25) 8
  rw [entry_sub,sub_eq_zero,entry_add,quiet_integral hq g hi,add_zero,down_horizontal] at heq
  exact heq

end J2.FourClusters
