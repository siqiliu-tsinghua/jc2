module

public import J2.FourHundred.FifteenThreeRegular

/-! # Returning from the regular depth-four chart -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

open Light

omit [CharZero K] [IsAlgClosed K] in
theorem back_shift (h : f.natDegree < 4) :
    ∃ u : K[X], u.eval 0 = 0 ∧
      reindex (dir 1 1) 5 1 (x K^4*y K+along f) = y K+along u := by
  obtain ⟨u,hu⟩ := (reindex_y (w:=dir 1 1) 5 (along_bound f)).of_along
  refine ⟨u,?_,?_⟩
  · have hz : border (reindex (dir 1 1) 5 1 (along f)) = 0 := by
      ext j
      rw [border_coeff,coeff_zero]
      by_contra hn
      obtain ⟨e,he,hh⟩ := reindex_hit (MvPolynomial.mem_support_iff.mpr hn)
      have hl := along_degree (show f.natDegree ≤ f.natDegree from le_rfl) 1 _ he
      rw [wt_dir] at hl
      rw [wt_dir,idx_eq_iff] at hh
      omega
    rw [hu,border_along] at hz
    exact C_eq_zero.mp hz
  · rw [map_add,hu,show x K^4*y K = MvPolynomial.monomial (idx 4 1) 1 by simp [monomial_pair],
      reindex_term,wt_dir,idx_left,idx_right]
    simp

omit [CharZero K] [IsAlgClosed K] in
theorem turn (hb : Bound (dir 1 1) P ↑n) (hg : Bound (mixed 4 1) P ↑m)
    (hd : f.natDegree < 4) (ht : Deep 4 n (translateY f (atInfinity n P)))
    (he : reindex (dir 1 1) 5 1 (x K^4*y K+along f) = y K+along g) :
    Bound (dir 1 1) (translateY g (reindex (mixed 4 1) ↑m 1 P)) ↑m := by
  obtain ⟨h,h'⟩ := hb.return_edge (l:=4) hg
  have hv := deep_iff_dvd.mp ht
  have hx : Bound (dir 1 1) (x K) ((dir 1 5) 0) := bound_x K _
  have hy : Bound (dir 1 1) (x K^4*y K+along f) ((dir 1 5) 1) := by
    apply Bound.add
    · exact (((bound_x K (dir 1 1)).pow 4).mul (bound_y K _)).mono (by decide)
    · exact along_degree (show f.natDegree ≤ 5 by omega) _
  have hw := h.reindex_subst hx hy (i:=1) (by
    rw [show x K = MvPolynomial.monomial (idx 1 0) 1 by simp [monomial_pair],reindex_term]
    simp [wt_dir])
  change _ = subst (x K) (reindex (dir 1 1) 5 1 _) _ at hw
  rw [he,h'] at hw
  norm_num at hw
  rw [translateY,← hw]
  intro d hd'
  obtain ⟨e,he',rfl⟩ := reindex_hit hd'
  have h₁ := x_order_le hv he'
  have h₂ := h.subst hx hy _ he'
  rw [wt_dir] at h₂
  rw [wt_dir,idx_left,idx_right,wt_dir]
  omega

theorem Setup.turn (s : Setup P Q U V f J) (h : ¬AtIndex U V 60 512 41 0) :
    ∃ u : K[X], u.eval 0 = 0 ∧ Bound (dir 1 1) (translateY u U) 60 ∧
      Bound (dir 1 1) (translateY u V) 100 := by
  obtain ⟨p,hp,h₁,h₂⟩ := common_infinity s.kell s.firstTotal s.total s.firstTop.bound s.firstNe
    (by rw [s.firstDeg]) (by decide) (l:=4) (by decide) rfl (s.regular h)
  obtain ⟨u,hu,he⟩ := back_shift hp
  refine ⟨u,hu,?_,?_⟩
  · rw [s.leftU]
    exact FifteenThree.turn s.firstTotal s.leftB hp h₁ he
  rw [s.rightV]
  exact FifteenThree.turn s.total s.rightB hp h₂ he


end J2.FourHundred.FifteenThree
