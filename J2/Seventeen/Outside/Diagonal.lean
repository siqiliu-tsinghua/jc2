module

public import J2.Seventeen.Outside.Pair

/-! # The diagonal cluster, including equality at depth two thirds -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q R G : Plane K} {H : K[X]} {J z : K}
    {a b i j k γ : ℕ} {w : Weight}

variable {d : K} {M : ℕ → ℕ → K}

theorem edge_entry (P : Plane K) (he : i+j = 42) :
    (edge 21 P 1 1).coeff j = entry P i j := by
  have hh : wt (dir (↑(1:ℕ)) (↑(1:ℕ))) (idx i j) = 42*↑(1:ℕ) := by
    rw [wt_dir,idx_left,idx_right]; omega
  have ht := profile_coeff (homogeneous_face _ _ P) (by decide : (1:Fin 2) ≠ 0)
    (by decide) hh
  rw [idx_right,coeff_face,ite_eq_left hh] at ht
  exact ht

theorem Frame.diagonal_entry (r : Frame 21 P 1 1) (h : Column 21 4 P Q R H J)
    (ho : (edge 21 P 1 1).rootMultiplicity 0 = 30) (hz : z ≠ 0)
    (hs : (edge 21 P 1 1).rootMultiplicity z = 12) :
    entry P 1 41 = -12*z := by
  have hm : (edge 21 P 1 1).Monic := by
    rw [Monic.def,← coeff_natDegree,r.degree,edge_entry _ (i := 0) rfl,← coeffX_coeff,
      coeffX_zero,h.first,← h.degree,← natDegree_pow,coeff_natDegree]
    exact (h.monic.pow _).leadingCoeff
  rw [← edge_entry _ (by decide : 1+41 = 42),two_roots hm hz (show _ = 30+12 from r.degree) ho hs,
    show 41 = 11+30 by rfl,coeff_X_pow_mul,sub_eq_add_neg,← map_neg,coeff_X_add_C_pow]
  norm_num [Nat.choose]
  ring

variable [CharZero K] [IsAlgClosed K] (r : Frame 21 P 1 1) (h : Column 21 4 P Q R H J)
    (ho : (edge 21 P 1 1).rootMultiplicity 0 = 30)
include r h ho

theorem Frame.diagonal_center (hj : j ≤ 3) (hg : y K^j ∣ G)
    (hv : Hit 21 P G 1 1 j 0 30) : False := by
  have hc := r.cluster h (by decide) (by decide) ho (by decide) (Or.inl rfl)
  rcases hc.main with hp|⟨hp,hs⟩
  · exact hv.kill (by decide : 0 < 1) (by decide : 0 < 1) (by decide)
      hp (zoom_y hg) (by omega)
  obtain ⟨w,l,_,hl,he,hw⟩ := hv.descend (by decide : 0 < 2) (by decide : 0 < 3)
    (by decide) hp (zoom_y hg)
  have hlt : l < 30 := lt_of_le_of_ne hl (he ▸ hs w)
  have := hw.trans (mul_le_mul_of_nonneg_right (by omega :
    (↑(3:ℕ):ℤ)*j-(↑(2:ℕ):ℤ)-↑(2*j:ℕ) ≤ 1) (Int.natCast_nonneg l))
  omega

theorem Frame.diagonal_kill (hj : j ≤ 3) (hg : y K^j ∣ G)
    (hv : Hit 21 P G 1 1 j z k)
    (ht : j = 3 → k = 12 → (border G).eval z = 0) : False := by
  obtain ⟨he,hs,_⟩ := r.hit hv
  by_cases hz : z = 0
  · subst z
    rw [ho] at he
    subst k
    exact r.diagonal_center h ho hj hg hv
  have hle := r.orbit hz
  have hw := hv.weight
  have hm := hw.trans (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hj) (Int.natCast_nonneg k))
  have he' : k = 12 := by omega
  subst he'
  have hj' : j = 3 := by omega
  subst j
  have hc := r.cluster h (by decide) (by decide) he (by decide) (Or.inr rfl)
  exact hv.kill (by decide : 0 < 1) (by decide : 0 < 1) (by decide)
    hc.outer (zoom_factor (ht rfl rfl)) (by decide)

theorem Frame.diagonal (m : Moments 21 4 P Q M) : Patterns P M := by
  let d := -(entry P 1 41)/12
  have he : entry P 1 41 = -12*d := by unfold d; ring
  refine Or.inr ⟨?_,?_,d,?_,he⟩
  · apply (m.sample 1 1 7 2).vanish h r.level (by decide) (by decide) (by decide)
      (by decide) (by decide) (t := 2) (by decide)
    exact fun _ _ hv => r.diagonal_kill h ho (j := 2) (by decide) (dvd_refl _) hv
      (by intro; contradiction)
  · apply (m.sample 1 1 7 1).vanish h r.level (by decide) (by decide) (by decide)
      (by decide) (by decide) (t := 1) (by decide)
    exact fun _ _ hv => r.diagonal_kill h ho (j := 1) (by decide) (dvd_refl _) hv
      (by intro; contradiction)
  have hs := (m.sample 1 1 8 4).sub (m.sample 1 1 7 3) (by decide) rfl d
  apply sub_eq_zero.mp
  apply hs.vanish h r.level (by decide) (by decide) (by decide) (by decide) (by decide)
    (t := 3) (by decide)
  intro z k hv
  refine r.diagonal_kill h ho (j := 3) (by decide) ⟨y K-MvPolynomial.C d,by ring⟩ hv ?_
  intro _ ht
  have hz := (r.hit hv).1.trans ht
  have hz' : z ≠ 0 := by intro e; rw [e,ho] at hz; contradiction
  have hd : d = z := mul_left_cancel₀ (by norm_num : (-12:K) ≠ 0)
    (he.symm.trans (r.diagonal_entry h ho hz' hz))
  simp [hd]
  ring

end J2.Seventeen
