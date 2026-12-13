module

public import J2.TwoTwentyFour.Fourth.Bounds

/-! # The two inequalities in the common fourth and seventh degree table -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFour.Fourth
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {e : ℕ} {a b c d t w l J : K}

structure Box (P : Plane K) (e : ℕ) : Prop where
  left : Bound (dir 2 (-1)) P e
  right : Bound (dir (-2) 3) P e
  edge : entry P e e ≠ 0

theorem Box.off (h : Box P e) {i j : ℕ} (hc : e+j < 2*i ∨ e+2*i < 3*j) :
    entry P i j = 0 := by
  by_contra hn
  have hh := mem_support_iff.mpr hn
  have h₁ := h.left _ hh
  have h₂ := h.right _ hh
  rw [wt_dir,idx_left,idx_right] at h₁ h₂
  omega

def line (w l : K) := C (w^4)⁻¹*(x K-y K-C (offset w l))

def out (a b c d w l : K) (e : ℕ) (P : Plane K) :=
  subst (line w l) (x K) (back a b c d e P)

theorem line_bound {r s m : ℤ} (hr : r ≤ m) (hs : s ≤ m) (hm : 0 ≤ m) (w l : K) :
    Bound (dir r s) (line w l) m :=
  Bound.C_mul ((((bound_x _ _).mono hr).sub ((bound_y _ _).mono hs)).sub
    ((bound_C _ _).mono hm)) _

theorem Side.box [CharZero K] (h : Side P e a b c d w l) (ha : a ≠ 0) (hw : w ≠ 0) :
    Box (out a b c d w l e P) e := by
  have hi : C (σ := Fin 2) (w^4)⁻¹*C (w^4) = 1 := by
    rw [← map_mul,inv_mul_cancel₀ (pow_ne_zero _ hw),map_one]
  have he : subst (line w l) (y K)
      (subst (x K) (slope w l) (back a b c d e P)) = out a b c d w l e P := by
    rw [subst_subst,subst_x,out]
    simp only [slope,line,map_add,map_mul,subst_C,subst_x,subst_y]
    congr 2
    linear_combination (x K-y K-C (offset w l))*hi
  have h₁ : Bound (dir 2 (-1)) (out a b c d w l e P) e := by
    rw [← he]
    exact (h.high_back ha hw).subst (line_bound (by decide) (by decide) (by decide) _ _) (bound_y _ _)
  have h₂ : Bound (dir (-2) 3) (out a b c d w l e P) e :=
    (h.low_back ha).subst (line_bound (by decide) (by decide) (by decide) _ _) (bound_x _ _)
  refine ⟨h₁,h₂,?_⟩
  by_contra hn
  have hd : Bound (dir 1 1) (out a b c d w l e P) (↑(2*e:ℕ)-1) := by
    intro m hm
    have hh := h₁ m hm
    have ht := h₂ m hm
    rw [wt_dir] at hh ht ⊢
    by_contra! hl
    have he' : m = idx e e := exp_ext (by rw [idx_left]; omega) (by rw [idx_right]; omega)
    rw [he'] at hm
    exact mem_support_iff.mp hm hn
  let V := y K-C (w^4)*x K-C (offset w l)
  have hv : Bound (axis 1) V 1 :=
    ((bound_y _ _).sub (((bound_x _ _).C_mul _).mono (by decide))).sub
      ((bound_C _ _).mono (by decide))
  have hf := hd.subst (bound_y K (axis 1)) hv
  have hi' : subst (y K) V (out a b c d w l e P) = back a b c d e P := by
    rw [out,subst_subst,subst_x]
    refine Eq.trans ?_ (subst_id _)
    simp only [line,V,map_sub,map_mul,subst_x,subst_y,subst_C]
    congr 2
    linear_combination x K*hi
  rw [hi'] at hf
  have ht := hf _ (mem_support_iff.mpr (h.edge_back ha))
  rw [wt_axis,idx_right] at ht
  omega

def slots (e : ℕ) : List (ℕ × ℕ) :=
  ((List.range (e+1)).flatMap (fun i => (List.range (e+1)).map (i,·))).filter
    (fun p => decide (2*p.1 ≤ e+p.2 ∧ 3*p.2 ≤ e+2*p.1))

theorem Box.slots_mem (h : Box P e) {i j : ℕ} (hn : entry P i j ≠ 0) :
    (i,j) ∈ slots e := by
  have h₁ : ¬ (e+j < 2*i ∨ e+2*i < 3*j) := fun hh => hn (h.off hh)
  simp [slots]
  omega

theorem slot_counts : (slots 4).length = 11 ∧ (slots 7).length = 27 := by decide +kernel

end J2.TwoTwentyFour.Fourth
