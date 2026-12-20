module

public import J2.SeventeenPair.Quintic
public import J2.SeventeenPair.Rows
public import J2.SeventeenLink.Flux

/-! # Two twelvefold branches bound the second variation -/

@[expose] public section
noncomputable section
namespace J2.SeventeenPair
open Polynomial Residue Poles SeventeenLink

variable {K : Type*} [Field K] {P Q H L T R U V W A B : Plane K} {z a b c d e w u v r s p q t J : K}
    {f g S G F M N D Z Y : K[X]} {m n i j k l : ℕ}

structure Frame (U V P Q : Plane K) : Prop where
  link : Gap 33 1 21 33 5 U V (ramify 2 P) (ramify 2 Q)
  pos : (border U).rootMultiplicity 1 = 12
  neg : (border U).rootMultiplicity (-1) = 12

theorem halve (h : Bound (axis 0) (ramify 2 P) (↑(2*n:ℕ))) : Bound (axis 0) P (n:ℤ) := by
  apply bound_of_coeffX
  intro i hi
  rw [← coeff_double]
  exact h.coeffX_zero (by omega)

theorem Frame.flux (h : Frame U V P Q) : GD.fluxRow 12 18 P Q = 0 :=
  zero_flux (halve (horizontal (m := 66) h.link.left h.link.first rfl))
    (halve (horizontal (m := 99) h.link.right h.link.second rfl))

theorem Frame.degree (h : Frame U V P Q) : (coeffX P 1).natDegree ≤ 44 := by
  have hx := zoom_degree U (42+2*1)
  have h₀ : zoom 1 1 U = x K^42*ramify 2 P := h.link.first
  rw [h₀,coeffX_pad,coeff_double] at hx
  exact hx

variable [CharZero K]

theorem Frame.variance_degree (h : Frame U V P Q)
    (hf : f.eval 0 = 1) (hg : g.eval 0 = -1)
    (ht : Bound (inward 16 3) (translateY f U) (-192))
    (hu : Bound (inward 16 3) (translateY g U) (-192)) :
    (24*border P*coeffX P 2-11*(coeffX P 1)^2).natDegree ≤ 77 := by
  let W := variance U (halfCut 66 U) (halfCut 64 (halfCut 66 U))
  have ha : Bound (dir 1 1) U (↑(66:ℕ)) := h.link.left
  have h₀ : zoom 1 1 U = x K^42*ramify 2 P := h.link.first
  have h₁ := half_double h₀ (m := 66) (n := 12) rfl
  have h₂ := half_double h₁ (m := 64) (n := 11) rfl
  have hb : Bound (dir 1 1) (halfCut 66 U) (↑(64:ℕ)) := half_level ha h₀ (n := 11) rfl
  have hc := half_level hb h₁ (n := 10) rfl
  have hw : Bound (dir 1 1) W (↑(128:ℕ)) :=
    (nat_bound (ha.mul hc) 12).sub (nat_bound (hb.mul hb) 11)
  have deep (p : K[X]) (hp : Bound (inward 16 3) (translateY p U) (-192)) :
      Bound (inward 16 3) (translateY p W) (-352) := by
    have hv := half_deep hp 66
    have he := half_deep hv 64
    unfold W variance
    simp only [map_sub,map_mul,map_ofNat]
    exact (nat_bound (hp.mul he) 12).sub (nat_bound (hv.mul hv) 11)
  have hz : zoom 1 1 W = x K^84*ramify 2 (variance P (radial 12 P) (radial 11 (radial 12 P))) := by
    unfold W variance
    simp only [map_sub,map_mul,map_ofNat,h₀,h₁,h₂]
    ring
  obtain ⟨hR,hr⟩ := variance_rows P
  rw [← hr]
  exact strip one_ne_zero (by simp) (by norm_num) hf hg hw (m := 352)
    (deep f ht) (deep g hu) hz hR (k := 11) (by decide) rfl

end J2.SeventeenPair
