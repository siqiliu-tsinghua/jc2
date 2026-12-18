module

public import J2.Horiz360.Light
public import J2.ElevenFive.Column
public import J2.Poles.Switched
public import J2.RatioMoment.Direction

/-! # The polynomial with switched denominator is too short for the fourth residue -/

@[expose] public section
noncomputable section
namespace J2.Horiz360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}
open MomentOrder

theorem eleven (h : ElevenFive.Column P Q f J)
    (hs : Poly Q (P^2) 60 L) (hd : (slice Q 60).coeff 80 ≠ 0)
    (hb : Bound (dir 1 5) Q 380) : False := by
  have hl := h.pole hs
  have hn : L ≠ 0 := fun he => hl (by rw [he,coeff_zero])
  obtain ⟨A,R,hA,hr,he⟩ := hs.data
  have ha : A ≠ 0 := fun he => hA (by rw [he,eval_zero])
  have hw : slice R (60-1) ≠ 0 := by
    rw [he]; exact mul_ne_zero (mul_ne_zero ha hs.nonzero) hn
  have hr' : Fraction (Q^1) (y K^0*P^2) 60 A R := by simpa using hr
  have hv := RatioMoment.direction hr' (by decide) (by decide) Below.start
    (by rw [pow_one];exact hs.height) (by decide)
    (show Bound (dir 1 5) (Q^1) 380 by rw [pow_one]; exact hb)
    (by decide) (j := 80) (by decide) (by rw [pow_one]; exact hd)
    (along_degree le_rfl 5) (i := (slice R (60-1)).natDegree)
    (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hw)
    h.source.swap (by decide) (by decide) (by decide)
  rw [he,natDegree_mul (mul_ne_zero ha hs.nonzero) hn,
      natDegree_mul ha hs.nonzero] at hv
  have := le_natDegree_of_ne_zero hd
  have := le_natDegree_of_ne_zero hl
  norm_num at hv
  omega

theorem track41 (g : Routed P Q H z 3 5 60 12 44 12 4 1 4 3 11 ⟨44,4,[]⟩) : False := by
  have w := g.centered.toNormal
  obtain ⟨T,hT⟩ := w.horizontal_data
  have hs := light hT g.centered (.inl rfl)
  obtain ⟨U,V,f,W,J,h,_,_,_,β,δ,_,hδ,rfl,rfl⟩ :=
    principal_with_scalars g.toBranch w rfl (n := 48) rfl (.inr (by
      intro a ha
      rw [hT.top_orders.2.2]
      have := hs a ha
      omega))
  have hu := g.leading_left.bound
  have hv := g.leading_right.bound
  rw [Nat.cast_one] at hu hv
  obtain ⟨S,hS⟩ := hT.switched_poly hs (by decide : 0 < 2) h.secondHeight h.other_top
    (hv.undo_center δ (z^4)) (hu.undo_center β (z^4))
  have hq := centerFace_column hv (by decide) (z^4)
  rw [g.degrees.right] at hq
  exact eleven ⟨h.face (by decide) (by decide) (by decide) (by decide),h.root⟩ hS
    (Bound.center_vertex (u := 4) (E := 20) hv (g.minimal.horizontal_right w.right).bound
      (mem_face_iff.mp w.right.mem).1 hδ (z^4) rfl)
    (hq.C_mul δ)

end J2.Horiz360
