module

public import J2.ElevenAdic.Edges

/-! # The two centered moment identities and the linear expansion of the first angle -/

@[expose] public section
noncomputable section
namespace J2.ElevenAdic
open Polynomial GD Good ElevenFive IsLocalRing

variable {K : Type*} [Field K] {j k i m n : ℕ} {f g : K[X]} {J a : K}
variable {O : ValuationSubring K}
local notation "E" => ResidueField O
local notation "red" => residue O

open Finset

theorem shift_zero (s : Normal O j k) :
    ∑ i ∈ range 12, (shift s.f).coeff i = 1 := by
  have hd := (shift_bound s.f).trans_lt (Nat.lt_succ_of_le s.system.df)
  simpa [shift_value,s.system.f0] using (Polynomial.eval_eq_sum_range' hd 1).symm

theorem shift_moment (s : Normal O j k) :
    ∑ i ∈ range 12, ((i:O)-j)*(shift s.f).coeff i = 0 := by
  have hd : (X*derivative (shift s.f)).natDegree < 12 := by
    apply Nat.lt_succ_of_le
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [Good.euler_coeff,coeff_eq_zero_of_natDegree_lt
      (((shift_bound s.f).trans s.system.df).trans_lt hi),mul_zero]
  have hv := Polynomial.eval_eq_sum_range' hd 1
  simp only [eval_mul,eval_X,one_mul,one_pow,mul_one,Good.euler_coeff,shift_slope,s.f₁] at hv
  simp only [sub_mul,sum_sub_distrib,← Finset.mul_sum,shift_zero,← hv,mul_one,sub_self]

def basis (R : Type*) [CommRing R] (j i : ℕ) : R[X] :=
  (1+X)^i-(1+X)^j-((i:R[X])-(j:R[X]))*((1+X)^j-(1+X)^(j-1))

theorem expand_shift (s : Normal O j k) :
    s.f = (1+X)^j + ∑ i ∈ range 12, C ((shift s.f).coeff i)*basis O j i := by
  have hd := (shift_bound s.f).trans_lt (Nat.lt_succ_of_le s.system.df)
  have ht := congrArg (compRingHom (1+X)) ((shift s.f).as_sum_range_C_mul_X_pow' hd)
  rw [map_sum] at ht
  simp only [coe_compRingHom,restore,mul_comp,pow_comp,C_comp,X_comp] at ht
  have hz := congrArg C (shift_zero s)
  have hh := congrArg C (shift_moment s)
  rw [map_sum,map_one] at hz
  rw [map_sum,map_zero] at hh
  simp only [map_mul,map_sub,map_natCast] at hh
  simp only [basis,mul_sub,Finset.sum_sub_distrib]
  simp_rw [← mul_assoc (C _) ((_:Polynomial O)-_)]
  simp only [← Finset.sum_mul,hz,← ht,one_mul]
  simp_rw [mul_comm (C _) ((_ : Polynomial O)-_)]
  rw [hh]
  ring

theorem Index.min (h : Index j k) (hi : i ≠ j) : west j ≤ wt j j i := by
  cases h <;> norm_num [wt,west,east] <;> omega

theorem Zoom.moment (h : Zoom O j k) :
    ∑ i ∈ range 12, (if wt j j i = west j then ((i:E)-j)*h.U i else 0) = 0 := by
  let T (i : ℕ) := h.ρ^(wt j j i-west j)*(((i:O)-j)*h.F i)
  have ht : ∑ i ∈ range 12, T i = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero (west j) h.nz)
    rw [mul_zero,Finset.mul_sum,← shift_moment h.s]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = j
    · subst i
      simp [T]
    unfold T
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (h.s.index.min hi),h.first]
    ring
  have he := congrArg red ht
  rw [map_sum,map_zero] at he
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = j
  · subst i
    simp [T]
  simp only [T,map_mul,map_pow,map_sub,map_natCast,U]
  split
  · rename_i hi
    rw [hi,Nat.sub_self,pow_zero,one_mul]
  have := h.s.index.min hi
  rw [h.rz,zero_pow (by omega),zero_mul]

end J2.ElevenAdic
