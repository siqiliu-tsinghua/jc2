module

public import J2.QuarticSeven.Edge

/-! # Transport through the slope 13/2 and monic normalization -/

@[expose] public section
noncomputable section
namespace J2.QuarticSeven
open Polynomial Residue Poles Cluster

open TripleSpectrum

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R U V W G H : Plane K} {z w v J : K} {i j p q : ℕ}
    {a b : K}

omit [CharZero K] [IsAlgClosed K] in
theorem border_zoom (G : Plane K) : border (zoom 13 2 G) = C ((border G).eval 0) := by
  obtain ⟨W,hW⟩ := zoom_at_zero (G := G-MvPolynomial.C ((border G).eval 0)) (by simp)
    (by decide : 1 ≤ 13) (by decide : 1 ≤ 2)
  have ht := congrArg border hW
  rw [map_sub,zoom,subst_C,map_sub,border_C,map_mul,pow_one,border_x,zero_mul] at ht
  exact sub_eq_zero.mp ht

theorem transfer (hp : Bound (inward 13 2) P (-117))
    (hq : Bound (inward 13 2) Q (-195))
    (hj : localJac 60 100 P Q = MvPolynomial.C J*x K^154) (hn : J ≠ 0)
    (h₁ : border (focus 13 2 9 P) = C a*cubic z^3) (ha : a ≠ 0)
    (h₂ : border (focus 13 2 15 Q) = C b*cubic z^5) (hb : b ≠ 0)
    (hz : z ≠ 0) (ho : Cover.Character 1 2 3 (focus 13 2 9 P))
    (hg : (border G).eval 0 ≠ 0) (hu : Value P (G*Q) 9 384 47 0)
    (hv : Value Q (G*P^2) 15 384 27 0) :
    ∃ A B : Plane K, ∃ L, Input A B z L := by
  let A := MvPolynomial.C a⁻¹*focus 13 2 9 P
  let B := MvPolynomial.C b⁻¹*focus 13 2 15 Q
  have he : Frame A B z (a⁻¹*b⁻¹*(2*J)) := by
    refine ⟨hz,by simp [hn,ha,hb],?_,?_,ho.scale _,?_⟩
    · rw [show A = _ from rfl,map_mul,border_C,h₁,← mul_assoc,← map_mul,inv_mul_cancel₀ ha,
        map_one,one_mul]
    · rw [show B = _ from rfl,map_mul,border_C,h₂,← mul_assoc,← map_mul,inv_mul_cancel₀ hb,
        map_one,one_mul]
    have hj' : localJac 3 5 (focus 13 2 9 P) (focus 13 2 15 Q) =
        MvPolynomial.C (2*J)*x K^9 := by
      have ht := inward_source hp hq hj
      norm_num at ht
      rw [← map_mul] at ht
      exact ht
    rw [show A = _ from rfl,show B = _ from rfl,localJac_scale,hj',← mul_assoc,← map_mul]
  have hu' : AtIndex (focus 13 2 9 P) (zoom 13 2 G*focus 13 2 15 Q) 9 128 3 0 := by
    refine hu.zoom_to (by decide) (a := 13) (b := 2) (by decide) (by decide) hp
      (n := 195) ?_ rfl (by decide)
    rw [map_mul,zoom_eq (m := 195) hq,mul_left_comm]
    rfl
  have hv' : AtIndex (focus 13 2 15 Q) (zoom 13 2 G*(focus 13 2 9 P)^2) 15 128 2 0 := by
    refine hv.zoom_to (by decide) (a := 13) (b := 2) (by decide) (by decide) hq
      (n := 234) ?_ rfl (by decide)
    rw [map_mul,map_pow,zoom_eq (m := 117) hp,mul_pow,← pow_mul,mul_left_comm]
    rfl
  refine ⟨A,B,_,he.unweight (border_zoom G) hg ?_ ?_⟩
  · unfold A B
    rw [mul_pow,← map_pow,mul_left_comm]
    exact hv'.scale_zero (inv_ne_zero hb) _
  unfold A B
  rw [mul_left_comm]
  exact hu'.scale_zero (inv_ne_zero ha) _

theorem input (h : Branch P Q H z 60 3 5 50 10 7 1 20 6 7) :
    ∃ w, ∃ A B : Plane K, ∃ L, Input A B w L := by
  obtain ⟨t,c,hc,hf⟩ := endpoints h
  obtain ⟨w,a,b,hw,ha,hb,hp,hq,h₁,h₂⟩ := mother h t
  obtain ⟨e,f,R,J,D⟩ := Cover.full_coordinates h (γ := 8) rfl rfl
  have he : e ≠ 0 := by
    intro hv
    apply pow_ne_zero 3 D.monic.ne_zero
    rw [← D.first,hv,map_zero,zero_mul,map_zero]
  have hne : f ≠ 0 := by
    intro hv
    apply pow_ne_zero 5 D.monic.ne_zero
    rw [← D.second,hv,map_zero,zero_mul,map_zero]
  rw [hf] at D
  obtain ⟨G,hg,hu,hv⟩ := moments D hc
  obtain ⟨hP,hP'⟩ := overlap (m := 3) h.leading_left.bound hp e
  obtain ⟨hQ,hQ'⟩ := overlap (m := 5) h.leading_right.bound hq f
  refine ⟨w,?_⟩
  refine transfer (z := w) (a := e*a) (b := f*b) hP hQ D.equation D.jn ?_
    (mul_ne_zero he ha) ?_ (mul_ne_zero hne hb) hw ?_ hg hu hv
  · rw [hP',map_mul,border_C,Nat.cast_ofNat,h₁,map_mul,mul_assoc]
  · rw [hQ',map_mul,border_C,Nat.cast_ofNat,h₂,map_mul,mul_assoc]
  rw [hP']
  exact Cover.from_mixed (by decide) hp _

end J2.QuarticSeven
