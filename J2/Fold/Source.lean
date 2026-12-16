module

public import J2.Fold.Rows

/-! # Reading a general source in folded Jacobian coordinates -/

@[expose] public section
noncomputable section
namespace J2.Fold
open MvPolynomial

variable {K : Type*} [Field K] {P Q R U V W : Plane K}
    {J b z : K} {i j k m n : ℕ}
    {r s u v a d : ℕ}

theorem read_scale (P : Plane K) (z : K) :
    read u (C z*P) k m = z*read u P k m := by
  unfold read
  split <;> simp [entry_scale]

theorem read_product (hp : Lower u P) (hq : Lower v Q) :
    read (u+v) (P*Q) k m = row (read u P) (read v Q) (coeffs (fun _ _ _ _ => 1)) k m := by
  by_cases ht : At (u+v) k m (6*k-m) (u+v+m-5*k)
  · rw [ht.read_eq,row_eq hp hq ht _ (fun _ _ _ _ => 1)
      (by intros; simp [coeffs]),entry_mul]
    simp [row]
  rw [read,ite_eq_right (by unfold At at ht; omega)]
  exact (not_ne_iff.mp (mt row_supported ht)).symm

theorem read_jac (hp : Lower (4*r) P) (hq : Lower (4*s) Q) :
    row (read (4*r) P) (read (4*s) Q) (coeffs (jacWeight r s)) k m =
      read (4*r+4*s) (y K*localJac (5*r) (5*s) P Q) k m := by
  by_cases ht : At (4*r+4*s) k m (6*k-m) (4*r+4*s+m-5*k)
  · rw [ht.read_eq,ht.jac hp hq]
  rw [read,ite_eq_right (by unfold At at ht; omega)]
  exact not_ne_iff.mp (mt row_supported ht)

theorem read_atom (ht : At u a d i j) (z : K) :
    read u (C z*(x K^i*y K^j)) k m = if k = a ∧ m = d then z else 0 := by
  by_cases he : k = a ∧ m = d
  · obtain ⟨rfl,rfl⟩ := he
    rw [ht.read_eq,entry_monomial,ite_eq_left (by simp),ite_eq_left (by simp)]
  rw [ite_eq_right he,read]
  split
  · rw [entry_monomial,ite_eq_right]
    unfold At at ht
    omega
  rfl

theorem read_pad (hp : Lower v P) (ht : At u a d i j) (z : K) :
    read (u+v) (C z*(x K^i*y K^j)*P) k m =
      if a ≤ k ∧ d ≤ m then z*read v P (k-a) (m-d) else 0 := by
  have hl : Lower u (C z*(x K^i*y K^j)) := by
    refine ((((bound_x K _).pow i).mul ((bound_y K _).pow j)).C_mul _).mono ?_
    unfold At at ht
    simp
    omega
  rw [read_product hl hp]
  simp only [row,read_atom ht,coeffs,Int.cast_one,one_mul,ite_mul,zero_mul]
  by_cases hh : a ≤ k ∧ d ≤ m
  · rw [ite_eq_left hh,Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr (by omega))]
    · rw [Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (by omega))]
      · simp
      · intro b _ hb
        simp [hb]
    intro b _ hb
    simp [hb]
  rw [ite_eq_right hh]
  apply Finset.sum_eq_zero
  intro b hb
  apply Finset.sum_eq_zero
  intro c hc
  rw [ite_eq_right]
  simp only [Finset.mem_range] at hb hc
  omega

def drop (G : Series K) (d : ℕ) : Series K := fun k m => G (k+d) (m+d)

theorem drop_row {G : Series K} (F : Series K)
    (h : ∀ i j, i < d ∨ j < d → G i j = 0) :
    row F G (coeffs (jacWeight r (s+d))) (k+d) (m+d) =
    row F (drop G d) (coeffs (jacWeight r s)) k m := by
  unfold row
  symm
  refine Finset.sum_congr_of_eq_on_inter ?_ ?_ ?_
  · intro a ha ha'
    simp only [Finset.mem_range] at ha ha'
    omega
  · intro a ha ha'
    simp only [Finset.mem_range] at ha ha'
    exact Finset.sum_eq_zero fun b _ => by rw [h _ _ (.inl (by omega)),mul_zero]
  intro a ha _
  simp only [Finset.mem_range] at ha
  refine Finset.sum_congr_of_eq_on_inter ?_ ?_ ?_
  · intro b hb hb'
    simp only [Finset.mem_range] at hb hb'
    omega
  · intro b hb hb'
    simp only [Finset.mem_range] at hb hb'
    rw [h _ _ (.inr (by omega)),mul_zero]
  intro b hb _
  simp only [Finset.mem_range] at hb
  rw [drop,show k+d-a = k-a+d by omega,show m+d-b = m-b+d by omega]
  simp only [coeffs,jacWeight,Nat.cast_add]
  congr 3
  ring

end J2.Fold
