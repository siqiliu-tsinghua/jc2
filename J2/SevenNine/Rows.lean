module

public import J2.SevenNine.Slots
public import J2.Check.Target

/-! # The nine bracket layers with the nonconstant source and the boundary rows -/

@[expose] public section
noncomputable section
namespace J2.SevenNine
open Check

variable {K : Type*} [Field K] {P Q U V H T B R S A D W L : Plane K}
    {z J a b c d e v s : K} {f g u G : Polynomial K} {i j k m n r : ℕ} {δ : Light.Duo K}

variable {σ : ℕ → K}

def edgeRow : ℕ → Row
  | 0 => [(p 3 0,1,1)]
  | 1 => [(p 2 0,1,1),(p 3 1,t 5,1)]
  | 2 => [(p 1 0,1,1),(p 2 1,t 5,1),(p 3 1,t 4,1)]
  | 3 => [(q 4 0,1,1)]
  | 4 => [(q 3 0,1,1),(q 4 1,t 5,1)]
  | 5 => [(q 2 0,1,1),(q 3 1,t 5,1),(q 4 1,t 4,1)]
  | 6 => [(q 1 0,1,1),(q 2 1,t 5,1),(q 3 1,t 4,1),(q 4 1,t 3,1),(q 3 2,t 5^2,1)]
  | 7 => [(q 3 1,1,1)]
  | _ => []

def extra (i j : ℕ) : Row :=
  if 6 = i ∧ 1 = j then [(source,1,1)]
  else if 0 = j ∧ i ≤ 5 then [(source,t i,-1)] else []

def system : System
  | 0,j => edgeRow j
  | _+1,0 => []
  | i+1,j+1 => bracket small large (i+1) (j+1) ++ extra i j

theorem Ready.side (h : Ready P Q u J) (j : ℕ) :
    rowValue (assign P Q u J) (edgeRow j) = 0 := by
  obtain ⟨hp,hp',hp'',hq,hq',hq'',hq'''⟩ := h.edge
  have hs := h.q31
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    simp (disch := decide) only [edgeRow,rowValue,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Int.cast_one,one_mul,value_one,mul_one,value_pow,read_p,read_q,read_t,add_zero,
      ← add_assoc]
    all_goals assumption
  | _+8 => rfl

theorem Ready.extra (h : Ready P Q u J) (i j : ℕ) :
    rowValue (assign P Q u J) (SevenNine.extra i j) = J/2*entry (arg u) i j := by
  rw [arg,entry_sub,entry_xy_one,← slice_coeff (along u),slice_along,SevenNine.extra]
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    simp [rowValue,value_one,read_src]
  split
  · rename_i he
    obtain ⟨rfl,he⟩ := he
    simp [rowValue,read_src,read_t he]
  rename_i hn
  split
  · have h₀ : u.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by have := h.ud; omega)
    simp [rowValue,h₀]
  simp [rowValue]

theorem Ready.rows [CharZero K] (h : Ready P Q u J) : Solution (assign P Q u J) system := by
  intro i j
  cases i with
  | zero => exact h.side j
  | succ i =>
    cases j with
    | zero => rfl
    | succ j =>
      have ht : jac P Q = MvPolynomial.C (J/2)*arg u := by
        apply mul_left_cancel₀ (show (2 : Plane K) ≠ 0 by norm_num)
        rw [h.equation,← mul_assoc,← show MvPolynomial.C (2 : K) = 2 by rw [map_ofNat],
          ← map_mul,show (2 : K)*(J/2) = J by ring]
      have hv : entry (x K*y K*jac P Q) (i+1) (j+1) = entry (jac P Q) i j := by
        rw [mul_assoc,← slice_coeff,slice_x_mul,slice_y_mul,Polynomial.coeff_X_mul,slice_coeff]
      have ha {σ : ℕ → K} (r s : Row) : rowValue σ (r++s) = rowValue σ r + rowValue σ s := by
        simp [rowValue]
      rw [system,ha (σ := assign P Q u J),row_bracket h.small h.large,hv,h.extra,ht,
        entry_scale,neg_add_cancel]

end J2.SevenNine
