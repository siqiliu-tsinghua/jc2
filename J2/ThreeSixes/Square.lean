module

public import J2.ThreeSixes.Contacts
public import J2.DoubleRim.Root
public import J2.DoubleRim.Read
public import J2.GD.Orders

/-! # A common square truncation with residual width seven -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixes
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] {P Q R U V W A B H S T G E L : Plane K}
    {f g p q : K[X]} {z w t d a b c j J : K} {i k m n l : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

namespace Frame

variable [IsAlgClosed K] (h : Frame P Q f J z a d)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem monic : MonicY P 40 := by
  refine ⟨h.left.vertical_degree,?_⟩
  have hl := h.left.slice_le h.left.vertical_degree (i := 0) (by decide)
  rw [eq_C_of_natDegree_le_zero hl,coeff_zero_eq_eval_zero,slice_border,h.face.first,
    show 2*20 = (f^2).natDegree by rw [natDegree_pow,h.face.degree],
    coeff_natDegree,(h.face.monic.pow 2).leadingCoeff,map_one]

theorem rows (hr : PowerRow 2 P i g) (hi : i < 13) (hd : g.natDegree < 20) : False := by
  have he : f ∣ g := by
    apply GD.dvd_of_orders h.face.monic.ne_zero
    intro w
    rcases h.roots.masses w with hw|hw|hw
    · rw [hw];omega
    · rw [hw];exact light h.face hw hr hi.le
    rw [hw];exact heavy (h.face.chart hw (by decide)) hr hi
  have := natDegree_le_of_dvd he hr.nz
  rw [h.face.degree] at this
  omega

/-- The thirteenth row is reached and it cannot be passed. -/
theorem square : ∃ T R : Plane K, P = T^2+x K^13*R ∧ border T = f ∧
    Rim 10 T d ∧ Rim 7 R d ∧ border R ≠ 0 ∧ 2 ≤ (border R).rootMultiplicity 0 := by
  obtain ⟨T,ht,hT,hl⟩ := h.left.square_root (m := 10) h.monic (by decide)
  have he := hT.border_sqrt h.face.degree h.face.monic (by decide) h.face.first hl
  have hn := short (S := T) (h.face.chart h.roots.six (by decide))
  obtain ⟨i,R,hr,hr'⟩ := first_nonzero_row
    (show P-T^2 ≠ 0 from fun h₀ => hn (by rw [h₀]; exact dvd_zero _))
  have hi : 0 < i := by
    by_contra! hi
    have hh := congrArg border hr
    rw [show i = 0 by omega,pow_zero,one_mul,map_sub,map_pow,h.face.first,he,sub_self] at hh
    exact hr' hh.symm
  have hh := h.left.sub (ht.power 2)
  rw [hr] at hh
  have entry : PowerRow 2 P i (border R) := ⟨hi,hr',T,R,hr,rfl⟩
  have h₁ : i = 13 := by
    rcases lt_trichotomy i 13 with hi'|hi'|hi'
    · apply (h.rows entry hi' ?_).elim
      have hv := (entry_row R i _).trans_ne
        (show (border R).coeff (border R).natDegree ≠ 0 from leadingCoeff_ne_zero.mpr hr')
      rw [← hr] at hv
      have hw := hl _ (MvPolynomial.mem_support_iff.mpr hv)
      rw [wt_axis,idx_right] at hw
      omega
    · exact hi'
    exact (hn (by rw [hr]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ hi') _)).elim
  subst i
  exact ⟨T,R,by rw [← hr];ring,he,ht,DoubleRim.unpad hh rfl,hr',
    light h.face h.roots.origin entry le_rfl⟩

end Frame

end J2.ThreeSixes
