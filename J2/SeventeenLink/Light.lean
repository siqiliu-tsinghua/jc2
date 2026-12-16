module

public import J2.SeventeenLink.Flux

/-! # The two ordinary blow-ups at a light fourfold root -/

@[expose] public section
noncomputable section
namespace J2.SeventeenLink
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W A B : Plane K} {z a b c d e w u v r s p q t J : K}
    {f g S G F M N D : K[X]} {m n i j k l : ℕ}

open GD Cluster

theorem unique_tangent (hp : Starts P 4) (hn : J ≠ 0)
    (hj : localJac 12 18 P Q = MvPolynomial.C J*x K^28)
    (hb : Bound (inward 1 1) P (-4)) :
    ∃ z, Starts (center z (focus 1 1 4 P)) 4 := by
  have hd : (border (focus 1 1 4 P)).natDegree = 4 :=
    hp.column_degree (by decide : 0 < 1) (by decide : 0 < 1) hb
  have he : border (focus 1 1 4 P) = col (front P 4 1 1) := hb.border_reindex 1
  have ht : border (focus 1 1 4 P) ≠ 0 := by intro hh; rw [hh,natDegree_zero] at hd; contradiction
  suffices ∃ z, (border (focus 1 1 4 P)).rootMultiplicity z = 4 by
    obtain ⟨z,hz⟩ := this
    exact ⟨z,row_center_starts ht hz⟩
  rw [he] at ht ⊢
  by_cases hz : (col (front P 4 1 1)).rootMultiplicity 0 = 4
  · exact ⟨0,hz⟩
  rw [row_order_zero] at hz
  obtain ⟨m,hm,hm'⟩ := profile_hit (coeff_natTrailingDegree_ne_zero.mpr ht)
  have hw : Wide (front P 4 1 1) := by
    refine ⟨_,hp.base,_,hm,?_⟩
    rintro rfl
    rw [idx_right] at hm'
    exact hz hm'.symm
  have hs : Split P P (front P 4 1 1) 1 1 4 1 1 := by
    refine ⟨hw.ne,homogeneous_face _ _ _,hw,hp.front_height (by decide) _,1,1,
      one_ne_zero,one_ne_zero,?_⟩
    simp
  exact unit_full (E := 12) (F := 18) (c := 2) (L := 5) hs hp hb
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (hj.trans (mul_comm _ _)) (by simpa using hn) (by decide) (by decide +kernel)

omit [CharZero K] [IsAlgClosed K] in
theorem ordinary_step {E n : ℕ} (he : 4 ≤ E) (hl : 3 ≤ n)
    (hj : localJac E 18 P Q = MvPolynomial.C J*x K^n)
    (hf : fluxRow E 18 P Q = 0) (hb : Bound (inward 1 1) P (-4)) :
    localJac (↑(E-4:ℕ)) 18 (focus 1 1 4 P) (zoom 1 1 Q) =
      MvPolynomial.C J*x K^(n-3) ∧
    (fluxRow (E-4) 18 (focus 1 1 4 P) (zoom 1 1 Q)).eval 0 = 0 := by
  have hh := unit_zoom (a := 1) (b := 1) (k := 4) (E := E) (F := 18) hb
    (by omega) (n := n) (by omega) (hj.trans (mul_comm _ _))
  have ht := flux_zoom (a := 1) (b := 1) (k := 4) (E := E) hb (by omega) (by decide) Q 18
  rw [hf] at ht
  rw [show 1+1*n-1*4 = n-3 by omega] at hh
  constructor
  · simpa [focus,show zoom 1 1 (MvPolynomial.C J) = MvPolynomial.C J by simp [zoom],mul_comm] using hh
  simpa [focus] using ht

/-- The second slope is unshifted in the coordinate with the linear
tangent removed. At the critical exponent this uses the zero flux. -/
theorem straight (hp : Starts P 4) (hn : J ≠ 0)
    (hj : localJac 12 18 P Q = MvPolynomial.C J*x K^28) (hf : fluxRow 12 18 P Q = 0) :
    ∃ z : K, ∃ B : Plane K,
      zoom 2 1 (translateY (C z*X) P) = x K^8*B ∧ (border B).rootMultiplicity 0 = 4 := by
  have hb := light_ordinary (E := 12) (F := 18) (c := 2) hp
    (by decide) (by decide) (by decide) hj hn
  obtain ⟨z,hz⟩ := unique_tangent hp hn hj hb
  obtain ⟨hj',hf'⟩ := ordinary_step (E := 12) (by decide) (by decide) hj hf hb
  let A := center z (focus 1 1 4 P)
  let T := center z (zoom 1 1 Q)
  have ha : localJac 8 18 A T = MvPolynomial.C J*x K^25 := by
    change localJac 8 18 _ _ = MvPolynomial.C J*x K^25 at hj'
    unfold A T
    rw [center,localJac_subst_y,hj']; simp [y]
  have ht : fluxRow 8 18 A T = 0 := by
    unfold A T
    rw [flux_center,constant_flux hj' (by decide) hf',zero_comp]
  have hw := light_ordinary (E := 8) (F := 18) (c := 1) hz
    (by decide) (by decide) (by decide) ha hn
  obtain ⟨hB,hfB⟩ := ordinary_step (E := 8) (by decide) (by decide) ha ht hw
  have hd := hz.column_degree (by decide : 0 < 1) (by decide : 0 < 1) hw
  refine ⟨z,focus 1 1 4 A,?_,fixed (E := 4) (R₀ := 18) hd hB hn hfB⟩
  have h₁ : zoom 1 1 P = x K^4*focus 1 1 4 P := zoom_eq hb
  have h₂ : zoom 1 1 A = x K^4*focus 1 1 4 A := zoom_eq hw
  have he : zoom 2 1 (translateY (C z*X) P) = zoom 1 1 (center z (zoom 1 1 P)) := by
    simp only [zoom,translateY,center,subst_subst,subst_x,subst_y,subst_C,map_add,
      map_mul,along_X,along_C,pow_one]
    congr 2
    ring
  rw [he,h₁,map_mul,map_pow,show center z (x K) = x K from subst_x _ _,map_mul,map_pow,
    show zoom 1 1 (x K) = x K by simp [zoom],h₂,← mul_assoc,← pow_add]

end J2.SeventeenLink
