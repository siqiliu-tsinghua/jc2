module

public import J2.ExtraTwentyThree.Budget
public import J2.ExtraTwentyThree.Slopes
public import J2.RationalMoment.Sharp
public import J2.Path.Apply

/-! # Excluding the twenty-threefold root above the horizontal partition of eighty-four -/

@[expose] public section
noncomputable section
namespace J2.ExtraTwentyThree
open Polynomial Residue Poles Minors TwentyThree

variable {K : Type*} [Field K] {P Q B R G T : Plane K}
    {A f g : K[X]} {z w J a b : K} {i j m n : ℕ} {M : ℕ → K[X]}
open scoped Classical
variable [CharZero K] [IsAlgClosed K]
variable {H : Plane K} {t : K}
    {p q l : ℕ}

theorem exclude (g : Routed P Q H z 2 3 84 28 76 28 3 1 8 2 23 ⟨76,4,[]⟩) : False := by
  obtain ⟨a,b,J,ha,hb,hf⟩ := Cover.face_coordinates g.toBranch
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨hn,hd,ho⟩ := h.top_orders
  have hw : J2.mixed 3 1 = dir (-1) 3 := by funext i; fin_cases i <;> simp
  have hu : Bound (J2.mixed 3 1) P 16 := g.leading_left.bound
  have hv : Bound (J2.mixed 3 1) Q 24 := g.leading_right.bound
  rw [hw] at hu hv
  let U := MvPolynomial.C a*P
  let V := MvPolynomial.C b*Q
  let F := GD.unitLeading (col H)
  have hF : Face 2 3 8 2 28 (left U) (right V) F J := by
    unfold left right U V
    rw [reindex_C_mul,reindex_C_mul,← hw]
    exact hf
  have hJ : Keller U V := by
    obtain ⟨c,hc,hj⟩ := g.minimal.keller
    refine ⟨a*(b*c),mul_ne_zero ha (mul_ne_zero hb hc),?_⟩
    unfold U V
    rw [jac_C_mul_left,jac_C_mul_right,hj,map_mul,map_mul]
  have hp : Bound (axis 1) U 56 := (h.minimal.horizontal h.left).bound.C_mul a
  have hn' : slice P 56 ≠ 0 := hn
  have hne : slice U 56 ≠ 0 := by
    rw [slice_scale]; exact mul_ne_zero (C_ne_zero.mpr ha) hn'
  have hd' : (slice U 56).natDegree = 168 := by
    rw [slice_scale,natDegree_mul (C_ne_zero.mpr ha) hn',natDegree_C,zero_add]
    exact hd
  have ho' (w : K) : (slice U 56).rootMultiplicity w = 2*(row T).rootMultiplicity w := by
    rw [slice_scale,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha) hn'),
      rootMultiplicity_C,zero_add]
    exact ho w
  have h₀ : (slice U 56).rootMultiplicity 0 = 152 := by
    rw [ho',show (row T).rootMultiplicity 0 = 76 from h.order_zero g.centered]
  have hs : (slice (left U) 56).eval 0 = 1 := by
    rw [slice_border,hF.first,← show (F^2).natDegree = 56 by rw [natDegree_pow,hF.degree],
      coeff_natDegree]
    exact (hF.monic.pow _).leadingCoeff
  obtain ⟨t,ht,ht',j,A,R,hj,hr,hr',hlo⟩ := loss hJ hp hne hd' h₀
    ((total_bound g.degrees.left).C_mul a) (hu.C_mul a) (hv.C_mul b) hs
    (marked g.toBranch (.inl rfl) small_light hF)
  have h₈ : (row T).rootMultiplicity t = 8 := by
    have h₂ := Cover.two_orders hne ht
    rw [ho'] at ht' h₂
    have hl := HorizontalStep.permitted g.toBranch h (t := t) (by omega) (by omega)
    by_contra hh
    rw [show (row T).rootMultiplicity t = 7 by omega] at hl
    exact (by decide +kernel : HorizontalStep.initial (denominator 8 2) 7 28 ≠ true) hl
  have ht₁ : (slice U 56).rootMultiplicity t = 16 := by rw [ho',h₈]
  have hA : A ≠ 0 := by
    intro hz
    rw [hz,zero_mul,rootMultiplicity_zero] at hlo
    omega
  rw [rootMultiplicity_mul (mul_ne_zero hA hne)] at hlo
  apply hlo.not_ge
  rcases light g.toBranch h h₈ ha with h₁|⟨h₁,h₂⟩
  · exact hr.regular_at_limit (d := 3) (E := 8) hp hJ hne hr' (by decide) (by omega)
      (by decide) (by rw [ht₁]) h₁ (by intro; omega)
  exact hr.regular_at_limit (d := 2) (E := 24) hp hJ hne hr' (by decide) hj
    (by decide) (by rw [ht₁]) h₁ (fun _ => h₂)

end J2.ExtraTwentyThree
