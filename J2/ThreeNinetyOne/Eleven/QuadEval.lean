module

public import J2.ThreeNinetyOne.Eleven.QuadCode
public import J2.ThreeNinetyOne.Eleven.Restricted

/-! # Interpretation of the sparse quadratic systems -/

@[expose] public section
namespace J2.ThreeNinetyOne.Eleven.QuadCheck
open Check GD
open Polynomial hiding eval eval_add eval_mul
local notation "L" => Good.linear

variable {K : Type*} [Field K] {σ : ℕ → K} {s t r : Series} {h T : K[X]}
    {k d i z : ℕ} {v : Check.Sum}

theorem fixed_ok (σ : ℕ → K) (v : Check.Sum) :
    ModelsCoeffs σ (fixed v) (C (eval σ v)) := by
  intro i
  rw [fixed,coeff_C]
  split <;> simp [eval]

theorem limit_ok (hh : ModelsCoeffs σ s h) (hd : h.natDegree ≤ d) :
    ModelsCoeffs σ (limit s d) h := by
  intro i
  rw [limit]
  split
  · exact hh i
  rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  rfl

theorem binom_ok (σ : ℕ → K) (k : ℕ) :
    ModelsCoeffs σ (binom k) (L (1:K)^k) := by
  intro i
  rw [binom,lin_coeff]
  split
  · simp [eval,value_one]
  next hi => simp [eval,Nat.choose_eq_zero_of_lt (by omega : k < i)]

theorem bound (b c : K) (k : ℕ) : (L (1:K)^k*quad b c).natDegree ≤ k+2 := by
  apply natDegree_mul_le.trans
  exact Nat.add_le_add (lin_degree _ _) (by unfold quad; compute_degree)

theorem piece_ok (σ : ℕ → K) (v : Check.Sum) :
    ModelsCoeffs σ (piece v) (quad (value σ 2) (eval σ v)) := by
  have h := ((ModelsCoeffs.const σ 1).plus
    ((fixed_ok σ [(2,1)]).prod (ModelsCoeffs.var σ))).plus
    ((fixed_ok σ v).prod ((ModelsCoeffs.var σ).pow 2))
  simp only [Int.cast_one,map_one,eval,one_mul,add_zero] at h
  exact h

theorem leading_ok (σ : ℕ → K) (k : ℕ) (v : Check.Sum) :
    ModelsCoeffs σ (leading k v) (L (1:K)^k*quad (value σ 2) (eval σ v)) := by
  apply limit_ok _ (bound _ _ _)
  rw [mul_comm]
  exact (piece_ok σ v).prod (binom_ok σ k)

theorem sixth_ok (hh : ModelsCoeffs σ s h) (hd : h.natDegree ≤ d) :
    ModelsCoeffs σ (sixth s d) (h^6) := by
  have h₂ := limit_ok (hh.prod hh) (natDegree_mul_le.trans (Nat.add_le_add hd hd))
  have h₃ := limit_ok (hh.prod h₂) (natDegree_mul_le.trans (Nat.add_le_add hd
    (natDegree_mul_le.trans (Nat.add_le_add hd hd))))
  rw [show h^6 = h*(h*h)*(h*(h*h)) by ring]
  exact h₃.prod h₃

theorem separated_ok (σ : ℕ → K) (k : ℕ) (v : Check.Sum) :
    ModelsCoeffs σ (separated k v) ((L (1:K)^k*quad (value σ 2) (eval σ v))^6) := by
  have hd : (quad (value σ 2) (eval σ v)).natDegree ≤ 2 := by unfold quad; compute_degree
  have he := sixth_ok (limit_ok (piece_ok σ v) hd) hd
  have hd' : (quad (value σ 2) (eval σ v)^6).natDegree ≤ 12 := by rw [natDegree_pow]; omega
  rw [mul_pow,mul_comm,← pow_mul]
  exact (limit_ok he hd').prod (binom_ok σ (k*6))

theorem D_ok (hh : ModelsCoeffs σ s h) : ModelsCoeffs σ (D s) (GD.radial h) := by
  intro i
  rw [D,eval_scaleSum,hh,GD.radial_coeff,Int.cast_natCast]

theorem first_ok (hh : ModelsCoeffs σ s h) :
    ModelsCoeffs σ (first s) (drift 6 1 1 1 h) := by
  have hx := ModelsCoeffs.var σ
  have hr := (((ModelsCoeffs.const σ 1).plus hx).prod ((D_ok hh).scalar 8)).diff
    (((ModelsCoeffs.const σ 43).plus (hx.scalar 44)).prod hh)
  convert hr using 1
  · rfl
  norm_num [drift,map_ofNat]
  ring

theorem drive_ok (hh : ModelsCoeffs σ s h) (z : ℕ) :
    ModelsCoeffs σ (drive s z) (secondDrive h 1 1 (z:K)) := by
  have hx := ModelsCoeffs.var σ
  have hd := first_ok hh
  have hr := (((ModelsCoeffs.const σ 1).plus hx).prod
    (((D_ok hd).scalar 8).diff (hd.scalar 48))).diff
    ((((hx.pow 2).prod ((D_ok hh).diff (hh.scalar 5)))).scalar (2*z))
  convert hr using 1
  · rfl
  rw [secondDrive,drive₂,drift]
  norm_num [map_mul,map_ofNat]
  ring

theorem center_ok (hh : ModelsCoeffs σ s h) (ht : ModelsCoeffs σ t (h^6))
    (hm : missingMean (-drift 6 1 1 1 h*h^6) (z:K)) : eval σ (center s t z) = 0 := by
  have hb := ((first_ok hh).scalar (-1)).prod ht
  simp only [Int.cast_neg,Int.cast_one,map_neg,map_one,neg_mul,one_mul] at hb
  have hF := (hb.pow 2).diff (((ModelsCoeffs.var σ).pow 2).scalar z)
  rw [Int.cast_natCast] at hF
  rw [neg_mul] at hm
  exact (((hb.prod (hF.pow 3)).prod (hF.diff (D_ok hF))) 5).trans hm

theorem det_ok (hh : ModelsCoeffs σ s h) (hT : ModelsCoeffs σ r T)
    (ht : ModelsCoeffs σ t (h^6)) (i : ℕ) : eval σ (det s r t i) = minor h T i := by
  have hl (j : ℕ) : eval σ (low s r j) = column h T j := by
    simp only [low,eval_minus,eval_add,eval_mul,hh _,hT _,column]
  have hu (j : ℕ) : eval σ (high s t j) = columnHigh h j := by
    have hp := (D_ok hh).prod ht
    rw [mul_comm] at hp
    rw [high,eval_range,columnHigh]
    exact Finset.sum_congr rfl (fun k _ => by rw [eval_mul,hh,hp])
  rw [det,eval_minus,eval_mul,hl,hu,eval_mul,hl,hu,minor]

theorem system_ok (h : Restricted (L (1:K)^k*quad (value σ 2) (eval σ v)) (z:K)) :
    Zeroes σ (system k z v) := by
  have hh := leading_ok σ k v
  have ht := separated_ok σ k v
  have hr := drive_ok hh z
  simp only [Zeroes,system,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff]
  exact ⟨center_ok hh ht h.mean,(det_ok hh hr ht 1).trans h.first,
    (det_ok hh hr ht 2).trans h.second,fun _ => trivial⟩

end J2.ThreeNinetyOne.Eleven.QuadCheck
