module

public import J2.FourSix.Terminal
public import J2.Approx.DoubleWidth
public import J2.GD.Orders

/-! # The common truncation of the square root on the fourfold cover -/

@[expose] public section
noncomputable section
namespace J2.FourSix
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q U V T R : Plane K} {z b J : K} {f g : K[X]}
  {m n q : ℕ}

theorem strip (h : Level (dir 1 1) (x K^q*U) m) (he : m = q+n) :
    Level (dir 1 1) U n := by
  by_cases hz : U = 0
  · rw [hz]
    exact bound_zero _ _
  have hx : Top (dir 1 1) (x K) 1 :=
    top_of_homogeneous (MvPolynomial.isWeightedHomogeneous_X K _ 0) (MvPolynomial.X_ne_zero _)
  obtain ⟨a,ha⟩ := top_exists (dir 1 1) hz
  have := ((hx.pow q).mul ha).le h
  apply ha.bound.mono
  rw [dir_one] at this ⊢
  omega

/-- On the degree-four cover, the old origin is recovered by undoing the
    degree-five shear. The two total degree bounds refer to the shifted frame. -/
structure Frame (P Q : Plane K) (f : K[X]) (b J : K) : Prop where
  face : Face 2 3 26 9 26 P Q f J
  root : f.rootMultiplicity 0 = 2
  mass : ∀ z : K, z ≠ 0 → 0 < f.rootMultiplicity z → f.rootMultiplicity z = 6
  bn : b ≠ 0
  first : Level (dir 1 1) P 52
  second : Level (dir 1 1) Q 78
  low : Bound (inward 13 1) (subst (x K) (shiftY 5 (-b)) P) (-52)
  high : Bound (inward 13 1) (subst (x K) (shiftY 5 (-b)) Q) (-78)

namespace Frame
variable (h : Frame P Q f b J)
include h

theorem monic : MonicY P 52 := by
  apply Approx.monic_level h.first (by decide)
  · rw [h.face.first]
    exact h.face.monic.pow _
  rw [h.face.first,natDegree_pow,h.face.degree]

theorem start : Starts (subst (x K) (shiftY 5 (-b)) P) 4 :=
  Double.Column.starts ((border_shear P (by decide : 0 < 5) (-b)).trans h.face.first)
    h.face.monic.ne_zero h.root

variable [CharZero K] [IsAlgClosed K]

omit [CharZero K] in
theorem center_exists : ∃ z : K, z ≠ 0 ∧ f.rootMultiplicity z = 6 := by
  obtain ⟨z,hz,ht⟩ := nonzero_order h.face.monic.ne_zero
    (by rw [h.root,h.face.degree]; decide)
  exact ⟨z,hz,h.mass z hz ht⟩

theorem rows (hr : PowerRow 2 P q g) (hq : q < 34)
    (hd : g.natDegree < 26) (ht : q+g.natDegree ≤ 52) : False := by
  have h₀ : 2 ≤ g.rootMultiplicity 0 := by
    have := (hr.shift (by decide : 0 < 5) (-b)).initial_order (n := 2) (m := 2)
      (a := 13) (b := 1) (by decide) (by decide) h.start h.low (by decide)
    rw [row_order_zero]
    omega
  have hs (z : K) : f.rootMultiplicity z ≤ g.rootMultiplicity z ∨
      32 ≤ q ∧ 5 ≤ g.rootMultiplicity z ∧ f.rootMultiplicity z = 6 := by
    by_cases hz : z = 0
    · exact .inl (by rw [hz,h.root]; exact h₀)
    by_cases hn : 0 < f.rootMultiplicity z
    · have he := h.mass z hz hn
      have := order (h.face.chart he (by decide)) hr hq
      omega
    omega
  by_cases hl : q < 32
  · have he := GD.dvd_of_orders h.face.monic.ne_zero (q := g) (fun z => by have := hs z; omega)
    have := natDegree_le_of_dvd he hr.nz
    rw [h.face.degree] at this
    omega
  have hv : f^5 ∣ g^6 := by
    apply GD.dvd_of_orders (pow_ne_zero _ h.face.monic.ne_zero)
    intro z
    rw [order_pow h.face.monic.ne_zero,order_pow hr.nz]
    have := hs z
    omega
  have := natDegree_le_of_dvd hv (pow_ne_zero _ hr.nz)
  rw [natDegree_pow,natDegree_pow,h.face.degree] at this
  omega

/-- The order 34 is exact, even for the configuration where one child
    lies at the old center. -/
theorem common : ∃ T R : Plane K, P = T^2+x K^34*R ∧ border T = f ∧ border R ≠ 0 ∧
    Level (dir 1 1) T 26 ∧ Level (dir 1 1) R 18 := by
  obtain ⟨T,hT,ht,hl⟩ := h.monic.free_root (m := 26) h.first (by decide)
  have he := hT.border_sqrt h.face.degree h.face.monic (by decide) h.face.first hl
  obtain ⟨z,_,hz⟩ := h.center_exists
  have hn := short (S := T) (h.face.chart hz (by decide))
  obtain ⟨q,R,hr,hr'⟩ := first_nonzero_row
    (show P-T^2 ≠ 0 from fun h₀ => hn (by rw [h₀]; exact dvd_zero _))
  have hq : 0 < q := by
    by_contra! hq
    have hh := congrArg border hr
    rw [show q = 0 by omega,pow_zero,one_mul,map_sub,map_pow,h.face.first,he,sub_self] at hh
    exact hr' hh.symm
  have hh := h.first.sub ht.square_level
  rw [hr] at hh
  have h₁ : q = 34 := by
    rcases lt_trichotomy q 34 with hq'|hq'|hq'
    · apply (h.rows ⟨hq,hr',T,R,hr,rfl⟩ hq' ?_ (Bound.first_row hh hr')).elim
      have hv := (entry_row R q _).trans_ne
        (show (border R).coeff (border R).natDegree ≠ 0 from leadingCoeff_ne_zero.mpr hr')
      rw [← hr] at hv
      have hw := hl _ (MvPolynomial.mem_support_iff.mpr hv)
      rw [wt_axis,idx_right] at hw
      omega
    · exact hq'
    exact (hn (by rw [hr]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ hq') _)).elim
  subst q
  exact ⟨T,R,by rw [← hr]; ring,he,hr',ht,strip hh rfl⟩

end Frame

end J2.FourSix
