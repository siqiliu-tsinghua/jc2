module

public import J2.Opposite.Bound

/-! # Transport of the positive denominator to every opposite root -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Opposite

variable {K : Type*} [Field K] {P Q H F : Plane K} {z c : K}
  {r s A B g M b p k w u v D C₀ t : ℕ}

theorem shift_face {ω : Weight} {d : ℤ} (hp : Top ω P d) (hw : 0 < ω 1) (c : K) :
    Top ω (shift c P) d ∧ face ω d (shift c P) = face ω d P := by
  have hx := bound_x K ω
  have hy := (bound_y K ω).add ((bound_C ω c).mono hw.le)
  have he : face ω d (shift c P) = face ω d P := by
    rw [shift,hp.bound.face_subst hx hy,map_add,(bound_C ω c).face_zero hw,add_zero,
      show face ω (ω 0) (x K) = x K from
        (isWeightedHomogeneous_X K ω 0).weightedHomogeneousComponent_same,
      show face ω (ω 1) (y K) = y K from
        (isWeightedHomogeneous_X K ω 1).weightedHomogeneousComponent_same,subst_id]
  exact ⟨⟨hp.bound.subst hx hy,he.symm ▸ hp.ne⟩,he⟩

theorem scales_col (z : K) : Scales (fun F : Plane K => ((col F).rootMultiplicity z:ℤ)) := by
  intro V _ n a ha
  dsimp only
  rw [map_mul,map_pow,col_C]
  by_cases hr : col V = 0
  · rw [hr]; cases n <;> simp
  rw [Polynomial.rootMultiplicity_mul
      (mul_ne_zero (Polynomial.C_ne_zero.mpr ha) (pow_ne_zero _ hr)),
      Polynomial.rootMultiplicity_C,zero_add,order_pow hr,Nat.cast_mul]

variable [CharZero K]

theorem shift_branch (h : Branch P Q F z g r s M b u v D C₀ t) (c : K) :
    Branch (shift c P) (shift c Q) F z g r s M b u v D C₀ t := by
  have hw : 0 < mixed u v 1 := by rw [mixed_one]; exact h.crossing.up
  have hy := (bound_y K ordinary).add ((bound_C ordinary c).mono (by simp [ordinary]))
  obtain ⟨hk,he,hf⟩ := h.minimal.affine (shift_keller c) (bound_x K ordinary) hy
  obtain ⟨hp,hp'⟩ := shift_face h.leading_left hw c
  obtain ⟨hq,hq'⟩ := shift_face h.leading_right hw c
  obtain ⟨ht,ht'⟩ := shift_face h.crossing.top hw c
  refine ⟨hk,?_,h.edge,⟨⟨h.crossing.up,h.crossing.vp,ht,?_,?_⟩,h.crossing.above,?_⟩,
    h.base_ne,h.homogeneous,hp,hq,?_,h.root_ne,h.order⟩
  · unfold shift; rw [he,hf]; exact h.degrees
  · rw [ht']; exact h.crossing.height
  · rw [ht']; exact h.crossing.wide
  · rw [ht']; exact h.crossing.start
  · rw [hp',hq']; exact h.powers

variable [IsAlgClosed K]

theorem Edge.step (h : Edge P Q H r s A B p k w c)
    (b₀ : Branch P Q F z g r s M b u v D C₀ t) (a : K) :
    D ∣ C₀*(row H).rootMultiplicity a := by
  have hb := shift_branch b₀ c
  have hw : Beyond (mixed u v) (reverseDir p k) := by
    right
    rw [reverseDir,dir_zero,dir_one]
    have := h.pp
    have := h.slope
    omega
  have he := hb.transfer.dvd_beyond hb.minimal.keller hw h.first
    (μ := fun F => ((col F).rootMultiplicity a:ℤ)) (scales_col a)
  rw [hb.edge.cast_sum] at he
  obtain ⟨α,_,ha,_,hf,_⟩ := h.powers
  rw [hf,map_mul,map_pow,col_C,col_flip,
    Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr ha) (pow_ne_zero _ h.ne)),
    Polynomial.rootMultiplicity_C,zero_add,order_pow h.ne] at he
  exact cancel_step hb.degrees.left_pos he

end J2.Opposite
