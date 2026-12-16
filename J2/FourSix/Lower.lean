module

public import J2.FourSix.Stride

/-! # The finite-end face of the residual at the original nonzero translation -/

@[expose] public section
noncomputable section
namespace J2.FourSix
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q U V T R : Plane K} {z b J : K} {f g : K[X]}
  {m n q : ℕ}

theorem undo (P : Plane K) (b : K) :
    subst (x K) (shiftY 5 b) (subst (x K) (shiftY 5 (-b)) P) = P := by
  simp [subst_subst,shiftY,add_assoc]

theorem zoom_row (h : Bound (inward 5 1) P (-(m:ℤ)))
    (hf : col (J2.face (inward 5 1) (-(m:ℤ)) P) = f) :
    ∃ U, zoom 5 1 P = x K^m*U ∧ border U = f :=
  ⟨_,zoom_eq (a := 5) (b := 1) h,(h.border_reindex 1).trans hf⟩

namespace Frame
variable (h : Frame P Q f b J)
include h

theorem right : Bound (inward 5 1) Q (-30) := by
  have hQ := weaken (a := 13) (b := 1) (u := 5) (v := 1) (k := 6)
    h.high (by decide) (by decide)
  have ht := (shiftY_front hQ b).1
  rw [undo] at ht
  exact ht

theorem left : ∃ p : K, p ≠ 0 ∧ Layer 5 1 52 P 32 (C p*(X+C b)^4) := by
  have hP := weaken (a := 13) (b := 1) (u := 5) (v := 1) (k := 4)
    h.low (by decide) (by decide)
  obtain ⟨ht,he⟩ := shiftY_front hP b
  rw [undo] at ht he
  obtain ⟨p,hp,hs⟩ := h.start.mono_before (a := 13) (b := 1) (u := 5) (v := 1)
    h.low (by decide) (by decide)
  have h₀ : Starts P 4 := Double.Column.starts h.face.first h.face.monic.ne_zero h.root
  refine ⟨p,hp,h₀.top ht,?_⟩
  change col (front P 4 5 1) = _
  rw [he,hs]
  simp [shiftY]

variable [CharZero K]

theorem residue {p : K} (hj : Flux P Q U 117 J) (hp : p ≠ 0)
    (hl : Layer 5 1 52 P 32 (C p*(X+C b)^4)) :
    ∃ γ : K, Bound (inward 5 1) U (-15) ∧
      col (J2.face (inward 5 1) (-15) U) = C γ*(X+C b)^3 := by
  by_cases hu : U = 0
  · exact ⟨0,hu ▸ bound_zero _ _,by simp [hu]⟩
  obtain ⟨B,g,hg⟩ := layer_exists 5 1 (156-(117:ℤ)) hu
  by_cases hb : B < 24
  · exact ⟨0,hg.top.bound.mono (by omega),
      by rw [hg.top.bound.face_zero (by omega),map_zero,map_zero,zero_mul]⟩
  have hr := hj.rel hl hg h.right (by omega) (by decide)
  have h₀ := hl.ne (by decide)
  have hd : (C p*(X+C b)^4).natDegree = 4 := by
    rw [natDegree_C_mul hp,natDegree_pow,natDegree_X_add_C]
  have he := hr.degrees (by decide) h₀ (hg.ne (by decide)) (by omega)
  rw [hd] at he
  have := profile_degree hg
  have hB : B = 24 := by omega
  subst B
  have hs : RowRel 32 24 (C p*(X+C b)^4) ((X+C b)^3) := by
    unfold RowRel
    rw [derivative_mul,derivative_C,derivative_pow,derivative_pow]
    norm_num [map_ofNat]
    ring
  obtain ⟨γ,_,hγ⟩ := hr.unique hs (by decide) h₀ (hg.ne (by decide))
    (pow_ne_zero _ (X_add_C_ne_zero _))
  exact ⟨γ,hg.top.bound,hg.row.trans hγ⟩

/-- Both principal terms use the same translation b. The second
    amplitude is allowed to vanish. -/
theorem zoomed (hj : Flux P Q U 117 J) :
    ∃ P₀ E₀ : Plane K, ∃ p γ : K, p ≠ 0 ∧ zoom 5 1 P = x K^20*P₀ ∧
      zoom 5 1 U = x K^15*E₀ ∧ border P₀ = C p*(X+C b)^4 ∧ border E₀ = C γ*(X+C b)^3 := by
  obtain ⟨p,hp,hl⟩ := h.left
  obtain ⟨γ,hb,hg⟩ := h.residue hj hp hl
  obtain ⟨P₀,hP,hP'⟩ := zoom_row (m := 20) hl.top.bound hl.row
  obtain ⟨E₀,hE,hE'⟩ := zoom_row (m := 15) hb hg
  exact ⟨P₀,E₀,p,γ,hp,hP,hE,hP',hE'⟩

end Frame

end J2.FourSix
