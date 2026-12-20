module

public import J2.SeventeenLink.Taylor

/-! # Values and first derivatives forced at the two light roots -/

@[expose] public section
noncomputable section
namespace J2.SeventeenLink
open Polynomial Residue Poles

variable {K : Type*} [Field K]
    {P Q H L T R U V W A B : Plane K} {z a b c d e w u v r s p q t J : K}
    {f g S G F M N D : K[X]} {m n i j k l : ℕ}
variable {Z Y : K[X]}

theorem two_points (hr : r^2 = 1) : r = 1 ∨ r = -1 := by
  have he : (r-1)*(r+1) = 0 := by linear_combination hr
  rcases mul_eq_zero.mp he with he|he
  · exact Or.inl (sub_eq_zero.mp he)
  exact Or.inr (eq_neg_of_add_eq_zero_left he)

theorem base_jets (hr : r^2 = 1) (h : f = X^34*(X^2-1)^4) :
    (∀ i < 4, jetAt r f i = 0) ∧ jetAt r f 4 = 16 ∧ jetAt r f 5 = 576*r := by
  obtain ⟨ha,hb,hc⟩ := jet_formula hr 34 4 1
  rw [h]
  rw [mul_one] at ha hb hc
  refine ⟨ha,hb.trans ?_,hc.trans ?_⟩ <;> rcases two_points hr with rfl|rfl <;> norm_num

theorem first_jets (hr : r^2 = 1) (h : f = X^31*((X^2-1)^3*numerator Z)) :
    (∀ i < 3, jetAt r f i = 0) ∧ jetAt r f 3 = -32*Z.eval r ∧
    jetAt r f 4 = 64*(derivative Z).eval r-1568*r*Z.eval r := by
  obtain ⟨ha,hb,hc⟩ := jet_formula hr 31 3 (numerator Z)
  rw [h]
  refine ⟨ha,hb.trans ?_,hc.trans ?_⟩ <;> rcases two_points hr with rfl|rfl <;>
    norm_num [numerator,GD.radial,derivative_mul,derivative_pow,map_ofNat] <;> ring

theorem second_jets (hr : r^2 = 1) (h : f = X^28*((X^2-1)^2*Y)) :
    jetAt r f 2 = 4*Y.eval r ∧
    jetAt r f 3 = 116*r*Y.eval r+4*(derivative Y).eval r := by
  obtain ⟨_,hb,hc⟩ := jet_formula hr 28 2 Y
  rw [h]
  refine ⟨hb.trans ?_,hc.trans ?_⟩ <;> rcases two_points hr with rfl|rfl <;> norm_num

/-- The two light points impose four conditions each on the second row. -/
structure Contact (f Z : K[X]) (r : K) : Prop where
  vanish : ∀ i < 2, jetAt r f i = 0
  value : jetAt r f 2 = 24*(Z.eval r)^2
  slope : jetAt r f 3 = 1696*r*(Z.eval r)^2-128*Z.eval r*(derivative Z).eval r

variable [CharZero K] [IsAlgClosed K]

theorem contact_of_flux (g : Seventeen.Marked 21 P Q f J)
    (hf : GD.fluxRow 12 18 P Q = 0)
    (s : Inside P F S Z z d n) (hr : r^2 = 1) : Contact (coeffX P 2) Z r := by
  obtain ⟨h₀,h₄,h₅⟩ := base_jets hr s.first
  obtain ⟨h₁,h₃,h₄'⟩ := first_jets hr s.factor
  have hs : Starts (center r P) 4 := by
    have hn : (border (center r P)).coeff 4 ≠ 0 := by
      rw [border_center]
      exact h₄.trans_ne (by norm_num)
    have ht : border (center r P) ≠ 0 := fun hh => hn (by rw [hh,coeff_zero])
    refine ⟨ht,le_antisymm (natTrailingDegree_le_of_ne_zero hn) ?_⟩
    by_contra! hl
    apply coeff_natTrailingDegree_ne_zero.mpr ht
    rw [border_center] at hl ⊢
    exact h₀ _ hl
  have hj : localJac 12 18 (center r P) (center r Q) = MvPolynomial.C J*x K^28 := by
    have he : localJac 12 18 P Q = MvPolynomial.C J*x K^28 := g.equation
    rw [center,localJac_subst_y,he]; simp [y]
  obtain ⟨a,B,he,hm⟩ := straight hs g.jn hj (by rw [GD.flux_center,hf,zero_comp])
  obtain ⟨ht,hv⟩ := shifted he hm
  rw [h₃,h₄] at ht
  obtain rfl : a = Z.eval r/2 := by linear_combination ht/64
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have hh := hv i (by omega)
    rw [h₁ _ (by omega),h₀ _ (by omega)] at hh
    linear_combination hh/2
  · have hh := hv 2 (by decide)
    rw [h₃,h₄] at hh
    push_cast at hh
    linear_combination hh/2
  · have hh := hv 3 (by decide)
    rw [h₄',h₅] at hh
    push_cast at hh
    linear_combination hh/2

theorem Gap.contact (h : Gap 27 1 21 27 3 U V P Q) (g : Seventeen.Marked 21 P Q f J)
    (s : Inside P F S Z z d) (hr : r^2 = 1) : Contact (coeffX P 2) Z r := by
  exact contact_of_flux g h.flux s hr

omit [IsAlgClosed K] in
theorem contact_factor (hd : X^28 ∣ f) (h₁ : Contact f Z 1) (h₂ : Contact f Z (-1)) :
    ∃ Y, f = X^28*((X^2-1)^2*Y) := by
  have hc : IsCoprime (X:K[X]) (X^2-1) := by
    simpa using coprime_linear (v := (X^2-1:K[X])) (z := 0) (by simp)
  have hv : IsCoprime (X-C (1:K)) (X-C (-1)) := coprime_linear (by norm_num)
  have hr : (X^2-1)^2 ∣ f := by
    rw [show (X^2-1:K[X]) = (X-C 1)*(X-C (-1)) by simp; ring,mul_pow]
    exact hv.pow.mul_dvd (Cusp.local_divisor h₁.vanish) (Cusp.local_divisor h₂.vanish)
  obtain ⟨Y,hy⟩ := hc.pow.mul_dvd hd hr
  exact ⟨Y,hy.trans (mul_assoc ..)⟩

def reduced (Z Y : K[X]) := 24*Y-11*(numerator Z)^2

omit [CharZero K] [IsAlgClosed K] in
theorem Contact.reduced_values (h : Contact f Z r) (hr : r^2 = 1)
    (hy : f = X^28*((X^2-1)^2*Y)) :
    (reduced Z Y).eval r = -32*(Z.eval r)^2 ∧
    (derivative (reduced Z Y)).eval r = 192*r*(Z.eval r)^2-64*Z.eval r*(derivative Z).eval r := by
  obtain ⟨hv,hs⟩ := second_jets hr hy
  rw [h.value] at hv
  rw [h.slope] at hs
  rcases two_points hr with rfl|rfl <;>
    norm_num [reduced,numerator,GD.radial,derivative_mul,derivative_pow,map_ofNat] at hv hs ⊢
  · constructor
    · linear_combination -6*hv
    linear_combination -6*hs+174*hv
  constructor
  · linear_combination -6*hv
  linear_combination -6*hs-174*hv

end J2.SeventeenLink
