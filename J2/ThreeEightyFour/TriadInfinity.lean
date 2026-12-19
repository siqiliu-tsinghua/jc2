module

public import J2.ThreeEightyFour.TriadWidth

/-! # Calculus of the width-five bound and the degree of a leading slice -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Triad
open Polynomial GD Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S U V T : Plane K} {A B f g : K[X]} {i j k n m : ℕ} {z w J a b c d u v : K}

/-- Substitute X=t⁻¹ and Y=t²(Y−G(t)), where the remaining Y has order three.
The auxiliary power t^L only clears denominators. -/
def Infinity (G : K[X]) (P : Plane K) (d : ℤ) :=
  ∃ L : ℤ, Bound (dir 1 (-2)) P L ∧ Bound (inward 3 1) (mirror G L P) (d-L)

variable {G : K[X]} {d₁ d₂ L : ℤ}
namespace Infinity
omit [CharZero K] [IsAlgClosed K]
theorem raise (h : Bound (dir 1 (-2)) P L) (he : Bound (inward 3 1) (mirror G L P) (d₁-L))
    (hh : L ≤ d₂) : Bound (inward 3 1) (mirror G d₂ P) (d₁-d₂) := by
  rw [mirror,h.reindex_raise hh,map_mul,map_pow,subst_x]
  apply (((bound_x K (inward 3 1)).pow (d₂-L).toNat).mul he).mono
  rw [inward,dir_zero]
  omega

theorem mono (h : Infinity G P d₁) (he : d₁ ≤ d₂) : Infinity G P d₂ := by
  obtain ⟨r,hb,hr⟩ := h
  exact ⟨r,hb,hr.mono (by omega)⟩

theorem sub (h : Infinity G P d₁) (k : Infinity G Q d₁) : Infinity G (P-Q) d₁ := by
  obtain ⟨r,hb,hr⟩ := h
  obtain ⟨s,ha,hs⟩ := k
  refine ⟨max r s,(hb.mono (le_max_left _ _)).sub (ha.mono (le_max_right _ _)),?_⟩
  rw [mirror,map_sub,map_sub]
  exact (raise hb hr (le_max_left _ _)).sub (raise ha hs (le_max_right _ _))

theorem add (h : Infinity G P d₁) (k : Infinity G Q d₁) : Infinity G (P+Q) d₁ := by
  obtain ⟨r,hb,hr⟩ := h
  obtain ⟨s,ha,hs⟩ := k
  refine ⟨max r s,(hb.mono (le_max_left _ _)).add (ha.mono (le_max_right _ _)),?_⟩
  rw [mirror,map_add,map_add]
  exact (raise hb hr (le_max_left _ _)).add (raise ha hs (le_max_right _ _))

theorem mul (h : Infinity G P d₁) (k : Infinity G Q d₂) : Infinity G (P*Q) (d₁+d₂) := by
  obtain ⟨r,hb,hr⟩ := h
  obtain ⟨s,ha,hs⟩ := k
  refine ⟨r+s,hb.mul ha,?_⟩
  rw [mirror,hb.reindex_mul ha,map_mul,show d₁+d₂-(r+s) = (d₁-r)+(d₂-s) by omega]
  exact hr.mul hs

theorem basic (G : K[X]) (h : Bound (dir 1 (-2)) P d₁) : Infinity G P d₁ := by
  refine ⟨_,h,?_⟩
  intro m _
  rw [wt_inward,sub_self]
  exact neg_nonpos.mpr (by positivity)

theorem pow (h : Infinity G P d₁) (n : ℕ) : Infinity G (P^n) (n*d₁) := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,zero_mul]; exact basic _ (by simpa using (bound_C (dir 1 (-2)) (1:K)))
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul h

theorem degree (h : Infinity G P d₁) (hy : Bound (axis 1) P (↑j))
    (he : d₁+5*j ≤ n) : (slice P j).natDegree ≤ n := by
  obtain ⟨L,hl,hg⟩ := h
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_contra hh
  have hv := hl _ (MvPolynomial.mem_support_iff.mpr (show P.coeff (idx i j) ≠ 0 by
    rwa [← show (slice P j).coeff i = P.coeff (idx i j) from slice_coeff _ _ _]))
  rw [wt_dir,idx_left,idx_right] at hv
  let r := (L+2*j-i).toNat
  have hr : (r:ℤ) = L+2*j-i := by unfold r; omega
  have hh' : (slice (mirror G L P) j).coeff r ≠ 0 := by
    rw [mirror,(reindex_y _ hy).slice_moveY,slice_coeff,hl.reindex_entry (i := i) (by omega)]
    rwa [slice_coeff] at hh
  rw [slice_coeff] at hh'
  have hh'' := hg _ (MvPolynomial.mem_support_iff.mpr hh')
  rw [wt_inward,idx_left,idx_right] at hh''
  omega

end Infinity

def W (b : K) (f : K[X]) := along (base b^2)*y K-along f

omit [CharZero K] [IsAlgClosed K] in
theorem W_bound (b : K) (f : K[X]) : Bound (axis 1) (W b f) 1 := by
  apply Bound.sub _ ((along_bound f).mono (by decide))
  exact (along_bound (base b^2)).mul (bound_y K (axis 1))

omit [CharZero K] [IsAlgClosed K] in
theorem W_top (b : K) (f : K[X]) : slice (W b f) 1 = base b^2 := by
  have hy : slice (y K) 1 = 1 := by simpa using slice_y_pow (K := K) 1 1
  rw [W,slice_sub,slice_along_mul,hy,slice_along]; simp

omit [CharZero K] [IsAlgClosed K] in
theorem W_infinity (b : K) (hf : f.natDegree ≤ 2) :
    Infinity (correction b f) (W b f) (-1) := by
  have hd : (base b^2).natDegree ≤ 4 := by rw [natDegree_pow,base_degree]
  have h : Bound (dir 1 (-2)) (W b f) 2 :=
    ((along_degree hd _).mul (bound_y K _)).sub (along_degree hf _)
  have hx : X^3 ∣ slice (mirror (correction b f) 2 (W b f)) 0 := by
    have hy : slice (y K) 0 = 0 := by simpa using slice_y_pow (K := K) 1 0
    have hw : slice (W b f) 0 = -f := by rw [W,slice_sub,slice_along_mul,hy,slice_along]; simp
    rw [mirror,move_next (m := 0) (reindex_y _ (W_bound b f)),rev_slice h (n := 2) (by decide),
      rev_slice h (n := 4) (by decide),hw,W_top,reflect_neg,rev_base b 2]
    convert dvd_neg.mpr (clear_error b f) using 1
    push_cast
    ring
  refine ⟨2,h,?_⟩
  intro t ht
  rw [wt_inward]
  by_contra! hh
  have hv := X_pow_dvd_iff.mp hx (t 0) (by omega)
  rw [slice_coeff,entry,← show t 1 = 0 by omega,idx_eta] at hv
  exact MvPolynomial.mem_support_iff.mp ht hv

end J2.ThreeEightyFour.Triad
