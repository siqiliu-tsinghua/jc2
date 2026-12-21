module

public import J2.Local.Outward

/-! # Exterior orders beyond the horizontal direction

Start the rotation on the diagonal when the target has nonpositive second
weight. The first weight stays positive all along this part of the sector. -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K}
  {E F B L c : ℤ} {f g j : Polynomial K}

/-- The exterior face ratio used for the reverse order. -/
abbrev WideGuides (P : Plane K) (E : ℤ) (Q : Plane K) (F B : ℤ) : Prop :=
  Outward P E Q F B

theorem WideGuides.upper (h : WideGuides P E Q F B) : Guides P E Q F B :=
  Outward.upper h

variable [CharZero K]

theorem Tall.extend_right (h : Tall P E c f)
    (hj : WideGuides P E (localJac E F P Q) (E+F-c) (L-c))
    (hn : localJac E F P Q ≠ 0) (hl : L ≤ E+B) (ht : Guides P E Q F B) :
    WideGuides P E Q F B := by
  intro v u t hv hpos hP hQ
  by_cases hv' : 0 < v 1
  · exact ht hv' hpos hP hQ
  have hx : 0 < v 0 := hv.resolve_left hv'
  obtain ⟨a,hp⟩ := top_exists (dir 1 1) hP.nonzero
  obtain ⟨b,hq⟩ := top_exists (dir 1 1) hQ.nonzero
  obtain ⟨d,hf⟩ := top_exists v hp.ne
  obtain ⟨e,hk⟩ := top_exists v hq.ne
  have hd : dir 1 1 0*v 1 < v 0*dir 1 1 1 := by simp; omega
  have ha : dir 1 1 0*E < a := by
    obtain ⟨m,hm,he⟩ := hP.realized
    have hv₁ := hp.bound m hm
    rw [wt_pair] at he hv₁
    apply lt_of_mul_lt_mul_left _ hx.le
    have hx' : 0 < dir 1 1 0 := by decide
    linear_combination v 0*hv₁ - dir 1 1 0*he + dir 1 1 0*hpos +
      mul_le_mul_of_nonneg_right hd.le (Int.natCast_nonneg (m 1))
  have he := ht (by decide : 0 < dir 1 1 1) ha hp hq
  obtain ⟨l,hb,hlt⟩ := h.right_gap hj hn hl (by decide) ha hp hq he
  have hc : localJac E F (face (dir 1 1) a P) (face (dir 1 1) b Q) = 0 := by
    rw [← hp.bound.face_localJac hq.bound]
    exact hb.face_zero hlt
  have hi := local_extrema hc hf hk
  apply h.right_rotate hj hn hl hx hP hQ hpos (by decide) hd hp hq hf hk he
  apply mul_left_cancel₀ (sub_pos.mpr ha).ne'
  linear_combination E*hi + (d-v 0*E)*he

theorem Tall.wide_guide [IsAlgClosed K] (h : Tall P E c f)
    (k : Layer 0 1 F Q B g) (l : Layer 0 1 (E+F) (localJac E F P Q) L j)
    (hr : RowRel E (L-c) f j)
    (hj : WideGuides P E (localJac E F P Q) (E+F-c) (L-c)) :
    WideGuides P E Q F B := by
  have hl := l.top.le (h.first.jac_bound k)
  exact h.extend_right hj l.top.nonzero (by omega) (h.guide k l hr hj.upper)

variable [IsAlgClosed K]

/-- A single monomial source gives two independent divisibilities
on every right face of positive shifted degree. -/
theorem Tall.right_outer {i : ℕ} {J : K} (h : Tall P E c f) (k : Layer 0 1 F Q F g)
    (hn : J ≠ 0) (hi : (i:ℤ) = E+F-c)
    (he : localJac E F P Q = C J*x K^i) :
    WideGuides P E Q F F ∧
    ∀ ⦃w a⦄, 0 < w 0 → w 0*E < a → Top w P a → ∀ z : K,
      E ∣ F*((faceCol w a P).rootMultiplicity z:ℤ) ∧
      E ∣ c*((faceCol w a P).rootMultiplicity z:ℤ) :=
  h.right_orders k hn hi he

end J2
