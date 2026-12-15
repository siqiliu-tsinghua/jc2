module

public import J2.FivePlace.Rows
public import J2.FivePair.Finish
public import J2.TwoEighty.Single
public import J2.Poles.OuterPrincipal

/-! # Single and paired fivefold points with an additional horizontal place -/

@[expose] public section
noncomputable section
namespace J2.FivePlace
open Polynomial Residue Moment Light Poles

variable {K : Type*} [Field K] {P Q : Plane K} {f W p : Polynomial K} {J z : K}

theorem lead (z : K) : MomentLead 3 4 2 (Moment.linear z*y K^2) := by
  have hx := (bound_x K (inward (↑(3:ℕ)) (↑(4:ℕ)))).C_mul z
  have h₀ : Bound (inward 3 4) (1:Plane K) 0 := by simpa using bound_C (inward 3 4) (1:K)
  have hl : Bound (inward (↑(3:ℕ)) (↑(4:ℕ))) (Moment.linear z) (-((↑(3:ℕ):ℤ)*↑(0:ℕ))) := by
    simpa [Moment.linear] using h₀.sub (hx.mono (by decide))
  have hu : initialCol (Moment.linear z) 3 4 0 = 1 := by
    rw [initialCol,hl.border_reindex,Moment.linear,map_sub,Nat.cast_zero,mul_zero,neg_zero,
      hx.face_zero (by decide : inward (↑(3:ℕ)) (↑(4:ℕ)) 0 < 0),sub_zero]
    have hh := MvPolynomial.isWeightedHomogeneous_C (inward (↑(3:ℕ)) (↑(4:ℕ))) (1:K)
    simp only [map_one] at hh
    rw [hh.weightedHomogeneousComponent_same,map_one]
  have hy := MomentLead.y K 3 4
  obtain ⟨hb,he⟩ := hl.initial_mul (hy.1.inward_power 2)
  exact ⟨hb,he.trans (by rw [hu,one_mul,hy.1.initial_power,hy.2,pow_one])⟩

variable [CharZero K] [IsAlgClosed K]

theorem Common.exclude (h : Common P Q p) (g : Face 4 5 4 3 12 P Q f J)
    (hz : f.rootMultiplicity 0 = 5)
    (hm : ∀ t, 1 < f.rootMultiplicity t → f.rootMultiplicity t = 5) : False := by
  by_cases hs : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 1
  · obtain ⟨B,R,hr,hb,he⟩ := h.linear_piece (j := 2) (by decide)
    have hv := g.single_moment (p := 1) (N := 256) (i := 6)
      (G := Moment.linear (p.eval 0)*y K^2) (R := B) (S := R)
      (by rw [pow_one]; exact hr) (by rw [pow_one]; exact hb) (by decide) hz
      (by decide) (by decide) hs (by decide) (by decide) (by decide) he
    exact TwoEighty.alone_of_value g hz hv (lead _)
  push Not at hs
  obtain ⟨t,ht,hs⟩ := hs
  have h₁ := hm t hs
  have ho (b : K) (hb : b ≠ 0) (hb' : b ≠ t) : f.rootMultiplicity b ≤ 1 := by
    by_contra! he
    have hw := three_orders g.monic.ne_zero hb hb' ht.symm
    rw [hm b he,hz,h₁,g.degree] at hw
    omega
  obtain ⟨_,_,_,_,_,_,hu⟩ := FivePair.PairRows.of_tests g ht hz h₁ ho h.tests
  exact hu.exclude

theorem lower (h : Principal 4 5 4 3 12 5 16 P Q f W J)
    (hp : CornerBound (dir 1 (↑(5:ℕ))) P 16 48)
    (hz : z ≠ 0) (ho : (slice P 48).rootMultiplicity z = 16)
    (hm : ∀ t, 1 < f.rootMultiplicity t → f.rootMultiplicity t = 5) : False := by
  obtain ⟨U,V,g,hx,he⟩ := h.lower_of_pure (fun t => t.unsplit (E := 16) (n := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl (by intro j h₁ h₂; norm_num at h₁ h₂; omega) (by decide +kernel)) hp
  have hy := g.right (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hx
  have hU : Box U 16 48 := ⟨hx,g.poly.height⟩
  have hV : Box V 20 60 := ⟨hy,g.secondHeight⟩
  obtain ⟨p,_,h₁,hp,hq⟩ := MomentLimit.reduced_pair hU hV (u := 33) g.equation g.jn
    (j := 2) (by decide) g.poly.origin g.other_top g.top hz (he ▸ ho)
    (r := 4) (s := 5) (k := 4) (d := 3) (by decide) (by decide) (by decide)
    (by decide) rfl rfl rfl rfl (by decide +kernel)
  exact Common.exclude ⟨hU,hV,g.poly.origin,h₁,hp,hq⟩
    (g.face (by decide) (by decide) (by decide) (by decide)) g.root hm

end J2.FivePlace
