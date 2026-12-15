module

public import J2.Fourteen.Pull
public import J2.Light.Hessian
public import J2.Poles.PrincipalBound

/-! # From the third residue to the degree-eighteen bound -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q R S H B : Plane K} {f : Polynomial K}
    {J z a b β c d : K} {γ m n i j : ℕ}

/-- Common input for the five rows, including the two free translation coefficients. -/
structure Regular (P Q : Plane K) (f : Polynomial K) (J : K) : Prop
    extends Column P Q f J where
  left_cap : Bound (axis 0) P 12
  right_cap : Bound (axis 0) Q 15
  shift : ∃ u : Polynomial K, u.eval 0 = 0 ∧
    Bound (axis 0) (translateY u (angular 4 P)) 4

variable [CharZero K] [IsAlgClosed K]

theorem Regular.frames (h : Regular P Q f J) : Frame 4 P ∧ Frame 5 Q := by
  obtain ⟨ht,_⟩ := h.end_form
  exact ⟨⟨⟨h.left_cap,h.hp⟩,ht.first⟩,⟨⟨h.right_cap,h.hq⟩,ht.second⟩⟩

theorem Regular.width (h : Regular P Q f J) :
    ∃ u : Polynomial K, u.eval 0 = 0 ∧
      let U := translateY u (angular 4 P)
      (8*border U*coeffX U 2 - 3*coeffX U 1^2).natDegree ≤ 18 := by
  obtain ⟨u,hu,hb⟩ := h.shift
  obtain ⟨T,ht,h₀,h₁⟩ := h.light
  obtain ⟨v,hh⟩ := h.frames.1.probe (by decide) (by decide) ht h₀ h₁ u
  have hv := v.reflected_hessian (a := 3) (n := 1) (by decide) hb
    (h.frames.1.vertical.translateY u) hh
  refine ⟨u,hu,?_⟩
  norm_num at hv
  exact hv

theorem input (h : Branch P Q H z 57 4 5 42 15 3 1 3 2 14) (ht : Third K) :
    ∃ U V : Plane K, ∃ f J, Regular U V f J := by
  obtain ⟨_,_,_,f,J,g,hk,_⟩ := Poles.input h (γ := 4) rfl rfl
  have hz : (f.comp (X+C (z^3))).rootMultiplicity 0 = 14 := by
    rw [order_comp g.monic.ne_zero (by rw [map_add,derivative_C]; simp),
      eval_add,eval_X,eval_C,zero_add,hk]
  have pack {U V W : Plane K} (d : Data 4 5 3 2 15 4 U V W (f.comp (X+C (z^3))) J) :
      Column U V (f.comp (X+C (z^3))) J :=
    ⟨d.toFace,hz,d.table.monic.bound,d.table.second.axis_of_level (by decide)⟩
  have g' := g.translate (z^3)
  have hw := (pack g').pole ht g'.table.poly
  rw [slice_coeff] at hw
  obtain ⟨U,V,R,h,hp,hq⟩ := g'.bounds_of_residue (by decide) (by decide) (by decide)
    (p := 4) (by decide) rfl (z := 0) (by omega) (by omega) hw
  have hh := pack h
  have hf : Frame 4 U := ⟨⟨hp,hh.hp⟩,hh.end_form.1.first⟩
  exact ⟨U,V,_,_,hh,hp,hq,hf.shift (hh.far hp hq (γ := 4) (by decide) h.table.second)⟩

end J2.Fourteen
