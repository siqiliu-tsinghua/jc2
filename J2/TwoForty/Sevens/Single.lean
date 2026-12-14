module

public import J2.Poles.PrincipalScale
public import J2.Moment.BoxQuotient
public import J2.TwoTwentyEight.Single

/-! # The second moment at a lone sevenfold point with nonconstant top row -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.Sevens
open Polynomial Poles Residue Moment TwoTwentyEight

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H Z : Plane K}
    {f W M D E U V N : Polynomial K} {J z b : K}
open OneSixtyEight.Seven

abbrev Base (P Q : Plane K) (f W : Polynomial K) (J : K) :=
  Principal 2 3 4 3 16 7 8 P Q f W J

variable (h : Base P Q f W J) (hs : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 1)
include h hs

theorem coefficients {G : Polynomial K} {j k : ℕ} (hj : k+1+j = 7)
    (hg : Poly P (y K^j*Q) 32 G) :
    (k = 6 → G.coeff 4 ≠ 0) ∧ (k = 4 → G.coeff 5 ≠ 0) := by
  have ht := HundredEight.seven_chart
    (h.chart (by decide) (by decide) (by decide) (by decide) (by decide))
  obtain ⟨B,u,m⟩ := model h.poly.height h.poly.origin 100
  have hP : (border P).rootMultiplicity 0 = 14 := by
    rw [h.first,order_pow h.monic.ne_zero,h.root]
  have h₁ : Bound (inward 1 2) (y K^7*Q) (-28) :=
    (((bound_y _ _).pow _).mul ht.second).mono (by decide)
  have ha : Quiet B (along u*(y K^7*Q)) 32 8 := by
    apply m.quiet (r := 28) (by decide) hP (by decide : 0 < 1) (by decide : 0 < 2)
      ht.first h₁ (h.source.multiple _)
    · intro i hi t hne hv
      rw [h.first,order_pow h.monic.ne_zero] at hv ⊢
      have := hs _ hne
      rw [show f.rootMultiplicity t = 1 by omega]
      omega
    · intro i hi
      omega
    · decide
  obtain ⟨Z,hZy,hZx,hZ⟩ := m.clear (by decide) (by decide)
    ((bound_y_pow _ _).mul h.secondHeight) ha
  have hn : (border P).coeff 14 ≠ 0 := by
    rw [← hP,row_order_zero]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr (by rw [h.first]; exact pow_ne_zero _ h.monic.ne_zero)
  have hw := Moment.bound ht.first h₁ (by rw [wt_inward,idx_left,idx_right]; decide) hn hZx hZ
  have hc : Quotient P Q Z 23 := ⟨⟨hZx,hZy⟩,hw,hZ⟩
  obtain ⟨u,σ,_,t,hσ⟩ := realize_of h.monic h.root h.first h.second ht h.equation h.jn hc
  have eq : y K^(k+1)*(y K^j*Q) = y K^7*Q := by rw [← mul_assoc,← pow_add,hj]
  have hr (i : ℕ) (hi : i < 8) : entry Z i k = G.coeff i :=
    m.compare hg (by decide) (by decide) (by rw [eq]; exact ha)
      (by rw [eq]; exact hZ) hi
  constructor
  · rintro rfl he
    exact hσ.fourth (by rw [t.z.read 4 6 rfl,hr 4 (by decide),he,mul_zero])
  rintro rfl he
  exact hσ.fifth (by rw [t.z.read 5 4 rfl,hr 5 (by decide),he,mul_zero])

theorem single (hp : CornerBound (dir 1 (↑(4+1:ℕ))) P 8 32) : False := by
  have hn := (coefficients h hs (k := 6) (j := 0) rfl (G := W) (by simpa using h.poly)).1 rfl
  obtain ⟨U,V,g,hU⟩ := h.lower hn (by decide) hp
  have hV := g.right (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hU
  have hu : Box U 8 32 := ⟨hU,g.poly.height⟩
  have hv : Box V 12 48 := ⟨hV,g.secondHeight⟩
  have h₀ : Moment.Order (Moment.turn 8 32 U) (Moment.turn 12 48 V) 32 48 1 := by
    refine ⟨MvPolynomial.C (-J)*y K^2,?_⟩
    rw [hu.turn_eqn hv g.equation (j := 2) (by decide)]
    ring
  obtain ⟨G,t,hg⟩ := hu.moment hv g.poly.origin (by decide) (d := 4) rfl
    (j := 2) (by decide) (by decide) (by simpa using h₀.power 1)
  exact (coefficients g hs (k := 4) rfl (t.poly_unit g.poly.origin)).2 rfl
    (coeff_eq_zero_of_natDegree_lt (by omega))

end J2.TwoForty.Sevens
