module

public import J2.Poles.Nested
public import J2.Residue.Side
public import J2.Cover.Axis

/-! # Descending a focused child through a cyclic cover -/

@[expose] public section
noncomputable section
namespace J2.Poles
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q U V : Plane K} {k l m n i j v : ℕ}
    {A : Plane K → Plane K → Prop}

theorem ramify_shear (v i : ℕ) (z : K) (U : Plane K) :
    subst (x K) (shiftY (v*i) z) (ramify v U) =
      ramify v (subst (x K) (shiftY i z) U) := by
  simp only [ramify,zoom,shiftY,subst_subst,subst_x,subst_y,map_add,map_mul,map_pow,
    subst_C,pow_zero,one_mul,pow_mul]

/-- The focused child is the pullback of an integral chart. -/
structure Covered (v : ℕ) (P Q : Plane K) (k l : ℕ)
    (A : Plane K → Plane K → Prop) : Prop where
  left : Bound (inward 1 1) P (-(k:ℤ))
  right : Bound (inward 1 1) Q (-(l:ℤ))
  realize : ∃ (a b : K) (U V : Plane K), child k a 0 P = ramify v U ∧
    child l b 0 Q = ramify v V ∧ A U V

theorem Covered.shift (h : Covered v P Q k l A) (ha : Stable A) (z : K) (hi : 2 ≤ i)
    (hz : z = 0 ∨ i ≡ 1 [MOD v]) :
    Covered v (subst (x K) (shiftY i z) P) (subst (x K) (shiftY i z) Q) k l A := by
  rcases hz with rfl|hc
  · simpa [shiftY,subst_id] using h
  obtain ⟨d,hd⟩ := (Nat.modEq_iff_dvd' (by omega : 1 ≤ i)).mp hc.symm
  have he : i = v*d+1 := by omega
  have hp : 0 < d := Nat.pos_of_ne_zero (by intro ht; rw [ht,mul_zero] at hd; omega)
  obtain ⟨a,b,U,V,h₁,h₂,h₃⟩ := h.realize
  rw [he]
  refine ⟨step_inward h.left _ _,step_inward h.right _ _,a,b,_,_,?_,?_,ha z hp h₃⟩
  · rw [child_shift h.left,h₁,ramify_shear]
  · rw [child_shift h.right,h₂,ramify_shear]

theorem ramify_cap (hv : 0 < v) (h : Bound (axis 0) (ramify v U) (↑(v*i:ℕ))) :
    Bound (axis 0) U i := by
  intro d hd
  have ht : idx (v*d 0) (d 1) ∈ (ramify v U).support := by
    apply mem_support_iff.mpr
    have hh := entry_zoom 0 hv U (d 0) (d 1)
    rw [zero_mul,add_zero,entry,entry,idx_eta] at hh
    rw [ramify,hh]
    exact mem_support_iff.mp hd
  have hh := h _ ht
  rw [wt_axis,idx_left] at hh
  rw [wt_axis]
  exact Nat.cast_le.mpr (Nat.le_of_mul_le_mul_left (Nat.cast_le.mp hh) hv)

theorem Covered.cap (h : Covered v P Q k l A) (hv : 0 < v)
    (hp : Bound ordinary P m) (hq : Bound ordinary Q n)
    (hi : k+v*i = m) (hj : l+v*j = n) :
    ∃ U V : Plane K, A U V ∧ Bound (axis 0) U i ∧ Bound (axis 0) V j := by
  obtain ⟨a,b,U,V,h₁,h₂,h₃⟩ := h.realize
  exact ⟨U,V,h₃,ramify_cap hv (h₁ ▸ child_left h.left (Cover.diag hp) hi),
    ramify_cap hv (h₂ ▸ child_left h.right (Cover.diag hq) hj)⟩

theorem Covered.lower [CharZero K] [IsAlgClosed K] {f g : Polynomial K} {J : K}
    {c : ℤ} {d γ : ℕ} (h : Covered v P Q k l A) (ha : Stable A)
    (hs : AxisData m n c d P Q f g J) (hg : 1 ≤ γ)
    (hp : Level (dir 1 γ) P m) (hc : Congruent P v m)
    (hv : 0 < v) (hi : k+v*i = m) (hj : l+v*j = n) :
    ∃ U V : Plane K, A U V ∧ Bound (axis 0) U i ∧ Bound (axis 0) V j := by
  obtain ⟨F,G,_,⟨_,h'⟩,h₁,h₂⟩ := hs.lower_keep hg hp
    (R := fun F G => Congruent F v m ∧ Covered v F G k l A) ⟨hc,h⟩ (by
      intro F G i z hi g hw
      have hz := g.1.pure_shift hw hs.mp
      exact ⟨g.1.shift hz,g.2.shift ha z hi hz⟩)
  exact h'.cap hv h₁ h₂ hi hj

end J2.Poles
