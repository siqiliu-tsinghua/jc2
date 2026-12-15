module

public import J2.ExtraSeven.Pair

/-! # A lone sevenfold point in the nonmonic degree forty column -/

@[expose] public section
noncomputable section
namespace J2.ExtraSeven
open Polynomial Residue Poles Moment DoubleSeven TwoTwentyEight

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q B H U V Z : Plane K} {f W G : K[X]} {J z b : K} {i j : ℕ}

open OneSixtyEight.Seven (Quotient realize_of)

structure Single (P Q : Plane K) (f : K[X]) (J : K) : Prop extends
    Face 2 3 4 3 20 P Q f J where
  root : f.rootMultiplicity 0 = 7
  small : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 1

theorem Single.read (h : Single P Q f J) (hp : Bound (axis 1) P 40)
    (hq : Bound (axis 1) Q 60) :
    ∃ Z, Quotient P Q Z 27 ∧ entry Z 5 4 ≠ 0 ∧ (AtIndex P Q 40 128 4 0 → False) := by
  have ht := HundredEight.seven_chart (h.at_zero h.root (by decide))
  obtain ⟨B,u,m⟩ := model hp (origin h.toFace) 128
  have hP : (border P).rootMultiplicity 0 = 14 := by
    rw [h.first,order_pow h.monic.ne_zero,h.root]
  have h₁ : Bound (inward 1 2) (y K^7*Q) (-28) :=
    (((bound_y _ _).pow _).mul ht.second).mono (by decide)
  have ha : Quiet B (along u*(y K^7*Q)) 40 8 := by
    apply m.quiet (r := 28) (by decide) hP (by decide : 0 < 1) (by decide : 0 < 2)
      ht.first h₁ (h.source.multiple _)
    · intro i hi t hne hv
      rw [h.first,order_pow h.monic.ne_zero] at hv ⊢
      have := h.small _ hne
      rw [show f.rootMultiplicity t = 1 by omega]
      omega
    · intro i hi
      omega
    · decide
  obtain ⟨Z,hy,hx,hZ⟩ := m.clear (by decide) (by decide) ((bound_y_pow _ _).mul hq) ha
  have hn : (border P).coeff 14 ≠ 0 := by
    rw [← hP,row_order_zero]
    exact coeff_natTrailingDegree_ne_zero.mpr (by rw [h.first]; exact pow_ne_zero _ h.monic.ne_zero)
  have hw := Moment.bound ht.first h₁ (by rw [wt_inward,idx_left,idx_right]; decide) hn hx hZ
  have hg : Quotient P Q Z 27 := ⟨⟨hx,hy⟩,hw,hZ⟩
  obtain ⟨_,_,_,t,hσ⟩ := realize_of h.monic h.root h.first h.second ht h.equation h.jn hg
  refine ⟨Z,hg,?_,?_⟩
  · intro he
    exact hσ.fifth (by rw [t.z.read 5 4 rfl,he,mul_zero])
  intro h₀
  have he := (m.prepared (by decide)).compare (k := 6) (by decide) (by decide) ha hZ (by decide) h₀
  exact hσ.fourth (by rw [t.z.read 4 6 rfl,he,mul_zero])

theorem Single.no_cap (h : Single P Q f J) (hp : Box P 8 40) (hq : Box Q 12 60) : False := by
  obtain ⟨Z,hZ,hn,_⟩ := h.read hp.right hq.right
  obtain ⟨a,_⟩ := read_three hp hq hZ.box (by decide) rfl (h := 7) rfl hZ.relation
  have ht := hp.turn_eqn hq h.equation (j := 2) (by decide)
  have hs : Order (Moment.turn 8 40 P) (Moment.turn 12 60 Q) 40 60 1 := by
    refine ⟨MvPolynomial.C (-J)*y K^2,?_⟩
    rw [ht]; ring
  have hu := hp.turn_top (origin h.toFace)
  have hv : Power (Moment.turn 8 40 P) (Moment.turn 12 60 Q) 40 60 1 := by simpa using hs.power 1
  have he := a.zero_ratio (i := 23) (by decide) hu hv.as_ratio (by decide) (by decide)
  rw [slice_coeff,hZ.box.read (show 5+2 = 7 from rfl) (show 4+23 = 27 from rfl)] at he
  exact hn he

end J2.ExtraSeven
