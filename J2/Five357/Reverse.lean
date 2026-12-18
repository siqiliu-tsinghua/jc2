module

public import J2.Five357.Frame

/-! # Ordering the Jacobian by distance from its top weight -/

@[expose] public section
noncomputable section
namespace J2.Five357
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q : Plane K}
    {η u v ν J : K} {r : ℤ} {i j m : ℕ}

def reverse (r : ℤ) (P : Plane K) := reindex (dir 3 1) r 0 P

def factor (u η ν : K) :=
  C ν*x K^10 + C u*(x K^7*y K) + C η*(x K^4*y K^2) + y K^3

theorem reverse_entry (h : Bound (dir 3 1) P r) (he : 3*(i:ℤ)+j+m = r) :
    entry (reverse r P) m i = entry P i j := by
  rw [reverse,entry,entry]
  conv_lhs => rw [P.as_sum,map_sum,coeff_sum]
  conv_rhs => rw [P.as_sum,coeff_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hh := h d hd
  rw [wt_dir] at hh
  rw [reindex_monomial,coeff_monomial,coeff_monomial,wt_dir]
  have h' : idx (r-((d 0:ℤ)*3+d 1*1)).toNat (d 0) = idx m i ↔ d = idx i j := by
    rw [idx_eq_iff]
    constructor
    · rintro ⟨h₁,rfl⟩
      exact exp_ext (by simp) (by rw [idx_right]; omega)
    · rintro rfl
      simp only [idx_left,idx_right,and_true]
      omega
  simp only [h']

theorem reverse_level (h : Bound (dir 3 1) P r) :
    Bound (dir 1 3) (reverse r P) r := by
  intro d hd
  obtain ⟨e,he,rfl⟩ := reindex_hit hd
  rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (h _ he)),wt_dir]
  omega

private theorem turn_bound (u η ν : K) : Bound (dir 3 1) (turn u η ν) 10 := by
  have hx := bound_x K (dir 3 1)
  exact ((((bound_C _ _).mono (by decide)).add ((hx.C_mul u).mono (by decide))).add
    (((hx.pow 2).C_mul η).mono (by decide))).add
      (((hx.pow 3).mul (bound_y _ _)).mono (by decide))

private theorem term (a i j : ℕ) :
    reindex (dir 3 1) a 0 (x K^i*y K^j) =
      x K^(a-(3*i+j))*y K^i := by
  have hh := reindex_term (dir 3 1) a 0 (idx i j) (1 : K)
  rw [monomial_pair,idx_left,idx_right,wt_dir,idx_left,idx_right,map_one,one_mul,one_mul] at hh
  rw [hh,show ((a:ℤ)-(i*3+j*1)).toNat = a-(3*i+j) by omega]

private theorem reverse_turn (u η ν : K) :
    reindex (dir 3 1) 10 0 (turn u η ν) = factor u η ν := by
  have h₁ : reindex (dir 3 1) 10 0 (x K) = x K^7*y K := by
    simpa using term (K := K) 10 1 0
  have h₂ : reindex (dir 3 1) 10 0 (x K^2) = x K^4*y K^2 := by
    simpa using term (K := K) 10 2 0
  have h₃ : reindex (dir 3 1) 10 0 (x K^3*y K) = y K^3 := by
    simpa using term (K := K) 10 3 1
  rw [turn,map_add,map_add,map_add,reindex_C,reindex_C_mul,reindex_C_mul,h₁,h₂,h₃]
  rfl

structure Raw (P Q : Plane K) (η u v ν J : K) : Prop where
  first : Bound (dir 1 3) P 7
  second : Bound (dir 1 3) Q 17
  left : entry P 0 0 ≠ 0
  right : entry Q 0 0 ≠ 0
  unit : ν ≠ 0
  nz : J ≠ 0
  low : entry P 1 2 = 0
  link : entry P 4 1 = η*entry P 0 2
  equation : localJac 7 17 P Q = C (-J)*(factor u η ν*factor v η ν)

theorem Frame.raw (h : Frame P Q η u v ν J) : Raw (reverse 7 P) (reverse 17 Q) η u v ν J := by
  refine ⟨reverse_level h.first,reverse_level h.second,
    (reverse_entry (j := 7) h.first (by decide)).trans_ne h.left,
    (reverse_entry (j := 17) h.second (by decide)).trans_ne h.right,h.unit,h.nz,
    (reverse_entry (j := 0) h.first (by decide)).trans h.low,?_,?_⟩
  · rw [reverse_entry (j := 0) h.first (by decide),reverse_entry (j := 1) h.first (by decide),
      h.link]
  have hs := h.first.reindex_bracket h.second 0 0 0
  rw [zero_add,zero_add,show (7:ℤ)+17-dir 3 1 0 = 21 by decide] at hs
  have he : localJac 7 17 (reverse 7 P) (reverse 17 Q) =
      reindex (dir 3 1) 21 0 (C (-J)*(y K*(turn u η ν*turn v η ν))) := by
    rw [reverse,reverse,hs]
    congr 1
    rw [show C (-J)*(y K*(turn u η ν*turn v η ν)) = -(y K*jac P Q) by
      rw [h.equation,map_neg]; ring]
    simp only [weightedEuler,dir_zero,dir_one,Int.cast_zero,jac]
    ring
  have hu : reindex (dir 3 1) (dir 3 1 1) 0 (y K) = 1 := by
    simpa using term (K := K) 1 0 1
  have hv : (21:ℤ) = dir 3 1 1+(10+10) := by decide
  rw [he,reindex_C_mul,hv,
    (bound_y K _).reindex_mul ((turn_bound u η ν).mul (turn_bound v η ν)),
    (turn_bound u η ν).reindex_mul (turn_bound v η ν),hu,one_mul,reverse_turn,reverse_turn]

end J2.Five357
