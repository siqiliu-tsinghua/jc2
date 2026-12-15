module

public import J2.SixMark.Data

/-! # The constant remainder and the degree-44 obstruction -/

@[expose] public section
noncomputable section
namespace J2.SixMark
open Polynomial Check

variable {L : Type*} [Field L] {σ : ℕ → L} {f g : L[X]} {a b c d l x y z : L}
variable [CharP L 5]

set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

omit [CharP L 5] in
theorem single (σ : ℕ → L) (i : ℕ) : Check.eval σ [(i,1)] = value σ i := by
  rw [Check.eval,Check.eval,Int.cast_one,one_mul,add_zero]

theorem solve (hr : Zeroes σ rest) (hk : value σ 5 ≠ 0) : value σ 7 = Check.eval σ solved := by
  have h₁ := hr.modProof (p:=5) (f:=(0,0,add rem₀ [(5^5,1)]))
    (c:=constantProof) (by decide +kernel)
  change Check.eval σ (add rem₀ [(5^5,1)]) = 0 at h₁
  rw [Check.eval_add,single,value_pow] at h₁
  have hn : Check.eval σ rem₀ ≠ 0 := by
    intro he
    rw [he,zero_add] at h₁
    exact pow_ne_zero 5 hk h₁
  have h₂ := hr.modProof (p:=5) (f:=(0,0,mul rem₀ (minus solved [(7,1)])))
    (c:=fifthProof) (by decide +kernel)
  change Check.eval σ (mul rem₀ (minus solved [(7,1)])) = 0 at h₂
  rw [Check.eval_mul,eval_minus,single] at h₂
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left hn)).symm

theorem impossible (hr : Zeroes σ rest) (hk : value σ 5 ≠ 0)
    (hl : Check.eval σ linear = 0) (hs : Check.eval σ square = 0) : False := by
  have h : Zeroes σ system := by
    intro e he
    rw [system,List.mem_cons,List.mem_cons] at he
    rcases he with rfl|rfl|he
    · exact hl
    · exact hs
    exact hr _ he
  exact hk (Lanes.power_zero (Descent.next h (solve hr hk) 5) (by decide) (by decide)
    finalCheck)

theorem remainder (hF : ModelsCoeffs σ (.table first) f)
    (hG : ModelsCoeffs σ (.table second) g)
    (hf : f.natDegree = 6) (hg : g.natDegree = 14)
    (h : f ∣ X*derivative f*g-C l) : Zeroes σ rest := by
  have hd : (X*derivative f*g).natDegree ≤ 20 := natDegree_mul_le.trans
    (Nat.add_le_add (natDegree_mul_le.trans (by
      rw [natDegree_X]
      exact Nat.add_le_add_left ((natDegree_derivative_le _).trans
        (by rw [hf] : f.natDegree-1 ≤ 5)) 1)) hg.le)
  have he := hF.division (((ModelsCoeffs.var σ).prod hF.deriv).prod hG)
    hf.le hd division
  have ht : f ∣ realize σ (rem₀::rest)-C l := by
    simpa only [sub_sub_sub_cancel_left] using dvd_sub h he.1
  have hz := eq_zero_of_dvd_of_natDegree_lt ht (by
    have hn := realize_lt σ (by decide : 0 < 6) he.2
    exact lt_of_le_of_lt (natDegree_sub_le ..) (by rw [natDegree_C,hf];omega))
  have h₀ (i : ℕ) (hi : 0 < i) :
      Check.eval σ (Series.table (rem₀::rest) i) = 0 := by
    rw [ModelsCoeffs.table,sub_eq_zero.mp hz,coeff_C,ite_eq_right hi.ne']
  intro p hp
  simp only [rest,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · exact h₀ 1 (by decide)
  · exact h₀ 2 (by decide)
  · exact h₀ 3 (by decide)
  · exact h₀ 4 (by decide)

end J2.SixMark
