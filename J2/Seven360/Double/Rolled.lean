module

public import J2.Seven360.Double.Sample

/-! # Leading pole coefficients after the polynomial translation -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Double

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}


open Minors

variable {u c : K} {L₁ : ℕ → K[X]}

def rolled (c : K) (q : K[X]) (L : ℕ → K[X]) :=
  shifted q (fun i => C c*X^(8+4*i)*L i)

omit [CharZero K] [IsAlgClosed K] in
theorem cleared_shift (q : K[X])
    (h : ∀ i ≤ 12, L' i*A = C c*X^(8+4*i)*L₁ i*B)
    (hj : j ≤ 12) :
    shifted q L' j*A = rolled c q L₁ j*B := by
  simp only [rolled,shifted,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => by
    rw [mul_assoc,h i (by have := Finset.mem_range.mp hi;omega)]
    simp only [mul_assoc]

omit [CharZero K] [IsAlgClosed K] in
theorem leading_roll (q : K[X]) (hj : j ≤ 12) (he : 24 ≤ d) (hu : u ≠ 0)
    (hg : ∀ i ≤ 12, At (d-pole i) ((L' i).comp (X+C z)) (u*(L₁ i).coeff (phase i))) :
    ∃ v, At (d-pole j) ((rolled c q L' j).comp (X+C z)) (u*v) ∧
      (j%3 ≠ 2 → v = c*z^(8+4*j)*(L₁ j).coeff (phase j)) := by
  have hf (i : ℕ) (hi : i ≤ 12) :
      At (d-pole i) ((C c*X^(8+4*i)*L' i).comp (X+C z))
        (u*(c*z^(8+4*i)*(L₁ i).coeff (phase i))) := by
    have h₀ := combine (index_zero ((C c*X^(8+4*i)).comp (X+C z))) (hg i hi)
    rw [Nat.zero_add,← mul_comp,eval_comp,eval_add,eval_X,zero_add,eval_C,
      eval_mul,eval_C,eval_pow,eval_X] at h₀
    convert h₀ using 1
    ring
  let S := ∑ i ∈ Finset.range j, slice (moveY q^j) i * (C c*X^(8+4*i)*L' i)
  have hs (m : ℕ) (hl : ∀ i < j, m ≤ d-pole i) : X^m ∣ S.comp (X+C z) := by
    unfold S
    rw [sum_comp]
    refine Finset.dvd_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [mul_comp]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow X (hl i hi')).trans (spotted (hf i (by omega)))) _
  rw [rolled,shifted_eq,add_comp]
  by_cases h₂ : j%3 ≠ 2
  · have hz := At.zero (hs (d-pole j+1) (by
      intro i hi
      unfold pole
      interval_cases j <;> omega)) (Nat.lt_succ_self _)
    exact ⟨_,by simpa only [add_zero] using (hf j hj).add hz,fun _ => rfl⟩
  have hd := hs (d-pole j) (by unfold pole;omega)
  obtain ⟨g,hg'⟩ := hd
  have hk : At (d-pole j) (S.comp (X+C z)) (g.eval 0) := ⟨g,hg',rfl⟩
  refine ⟨c*z^(8+4*j)*(L₁ j).coeff (phase j)+g.eval 0/u,?_,fun h => (h₂ h).elim⟩
  rw [mul_add,mul_div_cancel₀ _ hu]
  exact (hf j hj).add hk

end Double

end J2.Seven360
