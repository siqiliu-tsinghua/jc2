module

public import J2.Opposite.Bound

/-! # Both reduced rectangle bounds (253), (259), (260)

The minimal-pair intercept is a positive multiple of r. This gives
p ≤ w directly and removes the factor r/2 in the second inequality.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H : Plane K} {r s A B g p k w i j : ℕ} {c : K}

theorem reduced_gap (h : Normal P Q r s A B) : B+2*A.gcd B ≤ A := by
  obtain ⟨c,H,p,k,w,e⟩ := exists_edge h
  have hl := e.upper h.minimal.keller h.data.left_pos
  have hg : A.gcd B ∣ w := by
    have he : w+k*B = p*A := by exact_mod_cast eq_sub_iff_add_eq.mp e.weight
    rw [show w = p*A-k*B by omega]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_left A B) _)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_right A B) _)
  have hd := Nat.dvd_sub (Nat.gcd_dvd_left A B) (dvd_add hg (Nat.gcd_dvd_right A B))
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) hd
  have := Nat.le_of_dvd e.wp hg
  omega

theorem positive_edge (h : Normal P Q r s A B) (hnd : ¬ B ∣ A) :
    ∃ (a : K) (p k : ℕ), MinBad (translateX a P) (translateX a Q) ∧
      DegreeData (translateX a P).totalDegree (translateX a Q).totalDegree (A+B) r s ∧
      p.Coprime k ∧ Rising (translateX a P) r A B p k := by
  have ht := h.minimal.horizontal h.left
  obtain ⟨L,he⟩ := horizontal_clock h.minimal.keller ht (Nat.mul_pos h.data.left_pos h.pos)
  have hw := homogeneous_face (axis 1) (↑(r*B:ℕ)) P
  have hd : (row (stripe P (r*B))).natDegree = r*A :=
    Nat.cast_injective ((row_top hw ht.ne).unique h.left.stripe_top)
  have hp : 0 < (row (stripe P (r*B))).natDegree := by
    rw [hd]; exact Nat.mul_pos h.data.left_pos (h.pos.trans h.gt)
  have hl : L.natDegree ≤ 1 := by
    by_contra! hlt
    have hh := he.degree hp hlt
    rw [one_mul,hd] at hh
    exact hnd (Nat.dvd_of_mul_dvd_mul_left h.data.left_pos ⟨_,hh⟩)
  obtain ⟨a,ha⟩ := he.linear_root hp hl
  have h' := h.translate a
  have h₀ : Top (-axis 0) (stripe (translateX a P) (r*B)) (-(↑(r*A:ℕ))) := by
    rw [stripe_translate ht.bound,← hd,← ha]
    exact translateX_bottom a hw ht.ne
  obtain ⟨u,v,hs⟩ := first_slope h'.minimal h.data.left_pos (h.pos.trans h.gt)
    (h'.minimal.horizontal h'.left) h₀
  obtain ⟨p,k,hc,hr⟩ := primitive hs
  exact ⟨a,p,k,h'.minimal,h'.data,hc,hr⟩

omit [CharZero K] [IsAlgClosed K] in
theorem reduced_dvd (hb : 0 < B) (he : A*j = B*i) : A / A.gcd B ∣ i := by
  have hg := Nat.gcd_pos_of_pos_right A hb
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  refine ⟨j,?_⟩
  apply Nat.mul_right_cancel hg
  rw [mul_right_comm,mul_right_comm (A / A.gcd B),Nat.div_mul_cancel (Nat.gcd_dvd_right A B),
    Nat.div_mul_cancel (Nat.gcd_dvd_left A B),he]

omit [IsAlgClosed K] in
theorem endpoint (ht : Rising P r A B p k) (hk : MinBad P Q)
    (hd : DegreeData P.totalDegree Q.totalDegree g r s) (ha : B < A) :
    ∃ i j : ℕ, 2 ≤ j ∧ j < B ∧ A*j = B*i ∧ (p:ℤ)*j-k*i = (p:ℤ)-k ∧
      (p:ℤ)*(A-B:ℕ) = ((i:ℤ)-1)*(p*B-k*A:ℤ) ∧ i+B ≤ A+1 := by
  obtain ⟨i,j,hj,hb,he,hf⟩ := ht.endpoint hk hd ha
  have hl := hk.mixed_lower hd ht.up ht.top.bound
  have hii : 0 < i := Nat.pos_of_ne_zero (fun hi => by
    rw [hi,mul_zero] at he
    exact (Nat.mul_pos (by omega : 0 < A) (by omega : 0 < j)).ne' he)
  have hh : (p:ℤ)*(A-B:ℕ) = ((i:ℤ)-1)*(p*B-k*A:ℤ) := by
    rw [Nat.cast_sub ha.le]
    have he' : (A:ℤ)*j = B*i := by exact_mod_cast he
    linear_combination (p:ℤ)*he' - (A:ℤ)*hf
  have hle := mul_le_mul_of_nonneg_left hl (show 0 ≤ (i:ℤ)-1 by omega)
  rw [← hh,mul_comm] at hle
  have := le_of_mul_le_mul_left hle ht.up
  exact ⟨i,j,hj,hb,he,hf,hh,by omega⟩

theorem second_bound (h : Normal P Q r s A B) : A/A.gcd B+B ≤ A+1 := by
  by_cases hd : B ∣ A
  · rw [Nat.gcd_eq_right hd]
    obtain ⟨a,ha⟩ := hd
    have hp := h.pos
    have he := h.gt
    have ht : 1 ≤ a := by
      by_contra! hz; rw [ha,show a = 0 by omega,mul_zero] at he; omega
    rw [ha,Nat.mul_div_cancel_left _ hp]
    have hh := Nat.mul_le_mul_right (a-1) (show 1 ≤ B by omega)
    rw [Nat.mul_sub B,Nat.mul_one,one_mul] at hh
    omega
  obtain ⟨_,_,_,hk,he,_,hr⟩ := positive_edge h hd
  obtain ⟨i,j,hj,_,hh,_,_,hle⟩ := endpoint hr hk he h.gt
  have hi : 0 < i := Nat.pos_of_ne_zero (fun hi => by
    rw [hi,mul_zero] at hh
    exact (Nat.mul_pos (h.pos.trans h.gt) (by omega : 0 < j)).ne' hh)
  exact (Nat.add_le_add_right (Nat.le_of_dvd hi (reduced_dvd h.pos hh)) _).trans hle

end J2.Opposite
