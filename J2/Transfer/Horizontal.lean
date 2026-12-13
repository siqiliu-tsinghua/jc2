module

public import J2.Transfer.Branch
public import J2.Univariate.RootPower

/-! # Comparing a crossing with the last horizontal row

If the denominator forces every multiplicity to be a multiple of the
height, the horizontal clock reduces to an integral clock. It then
has just one root, so at equal heights the crossing reaches the very
last vertex.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q H : Plane K} {z : K}
  {g A b r s M B u v D c k : ℕ}

theorem Branch.corner (h : Branch P Q H z g r s M B u v D c k) :
    idx (r*M) (r*B) ∈ P.support :=
  (mem_face_iff.mp (mixed_right_mem (homogeneous_face _ _ _) h.crossing.vp
    h.crossing.height (mixed_scaled r M B u v))).1

variable [CharZero K] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem Branch.height_le (h : Branch P Q H z g r s M B u v D c k) (w : Normal P Q r s A b) :
    B ≤ b := by
  have hh := (w.minimal.horizontal w.left).bound _ h.corner
  rw [wt_axis,idx_right] at hh
  exact Nat.le_of_mul_le_mul_left (by omega : r*B ≤ r*b) h.degrees.left_pos

omit [CharZero K] [IsAlgClosed K] in
theorem Branch.slope_le (h : Branch P Q H z g r s M B u v D c k) (w : Normal P Q r s A b) :
    u*b ≤ D+v*A := by
  have hh := h.leading_left.bound _ (mem_face_iff.mp w.left.mem).1
  rw [wt_mixed,idx_left,idx_right,mixed_scaled,Nat.cast_mul] at hh
  have ht := le_of_mul_le_mul_left hh (Nat.cast_pos.mpr h.degrees.left_pos)
  exact_mod_cast sub_le_iff_le_add.mp ht

theorem Branch.height_dvd (h : Branch P Q H z g r s M B u v D c k) (w : Normal P Q r s A b) :
    D ∣ c*b := h.step_horizontal (w.minimal.horizontal w.left)

theorem Branch.last_vertex (h : Branch P Q H z g r s M B u v D c k) (w : Normal P Q r s A B)
    (hd : B ∣ A → ∀ t : ℕ, t ≤ A → D ∣ c*t → B ∣ t) : A = M := by
  obtain ⟨T,p,_,hn,hw,ha,hdeg,hp,_,he,_⟩ := w.mother
  have ht := row_ne hw hn
  obtain ⟨U,hu,hj⟩ := ha
  have huh : IsWeightedHomogeneous (axis 1) U 1 := by simpa [axis] using hu
  have hc : Clock 1 B (row T) (row U) 1 :=
    ⟨by decide,w.pos,ht,one_ne_zero,by simpa using row_eigen hw huh hj⟩
  have hpos : 0 < (row T).natDegree := by have := w.gt; omega
  obtain ⟨t,ht'⟩ : ∃ t : K, (row T).rootMultiplicity t = (row T).natDegree := by
    rcases le_or_gt (row U).natDegree 1 with hl|hl
    · exact hc.linear_root hpos hl
    have hh := hc.degree hpos hl
    rw [one_mul,hdeg] at hh
    exact hc.divisible_orders hpos fun t =>
      hd ⟨_,hh⟩ _ ((order_le_degree _ t).trans_eq hdeg) (h.step_root (w.minimal.horizontal w.left) hp he ht t)
  obtain ⟨a,ha,ha'⟩ := full_multiplicity ht hdeg (ht'.trans hdeg)
  unfold stripe at he
  have hz : t = 0 := by
    by_contra hz
    have htm : idx 0 (r*B) ∈ (stripe P (r*B)).support := by
      rw [mem_support_iff,← row_coeff (homogeneous_face _ _ _),he,map_mul row,row_C,map_pow row,
        ha',Polynomial.coeff_zero_eq_eval_zero]
      simp [hp,ha,hz]
    have hh := h.leading_left.bound _ (mem_face_iff.mp htm).1
    rw [wt_mixed,idx_left,idx_right,Nat.cast_zero,mul_zero,sub_zero,Nat.cast_mul,
      Nat.cast_mul,mul_left_comm] at hh
    have hle := le_of_mul_le_mul_left hh (Nat.cast_pos.mpr h.degrees.left_pos)
    have hpos : 0 < (v:ℤ)*M := mul_pos (Nat.cast_pos.mpr h.edge.pos)
      (Nat.cast_pos.mpr (Nat.zero_lt_of_lt h.edge.above))
    rw [h.edge.cast_weight] at hle
    omega
  have h₀ : idx (r*M) (r*B) ∈ (stripe P (r*B)).support :=
    mem_face_iff.mpr ⟨h.corner,by simp⟩
  rw [mem_support_iff,← row_coeff (homogeneous_face _ _ _),he,map_mul row,row_C,map_pow row,ha',
    hz,map_zero,sub_zero,mul_pow,← pow_mul,mul_comm A,← map_pow,← mul_assoc,← map_mul Polynomial.C,
    Polynomial.coeff_C_mul_X_pow] at h₀
  by_contra he'
  exact h₀ (ite_eq_right (fun hu' => he' (Nat.mul_left_cancel h.degrees.left_pos hu'.symm)))

end J2
