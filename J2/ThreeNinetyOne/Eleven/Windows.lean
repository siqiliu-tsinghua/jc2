module

public import J2.ThreeNinetyOne.Eleven.Sweep

/-! # The two quadratic centres at the early split -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V : Plane K} {z β J δ a : K} {l n : ℕ} {w : Weight}

def arc (a b c : K) : Plane K := y K+MvPolynomial.C a*x K^2+MvPolynomial.C b*x K+MvPolynomial.C c

def Window (P Q : Plane K) (a b c : K) : Prop :=
  Bound (dir 1 (-1)) (subst (x K) (arc a b c) P) 24 ∧
  Bound (dir 1 (-1)) (subst (x K) (arc a b c) Q) 30

omit [CharZero K] [IsAlgClosed K] in
theorem arc_subst (P : Plane K) (a b c : K) :
    subst (x K) (arc a b c) P =
      center c (subst (x K) (shiftY 1 b) (subst (x K) (shiftY 2 a) P)) := by
  rw [center,subst_subst,subst_x,subst_subst,subst_x]
  simp only [shiftY,map_add,map_mul,map_pow,subst_x,subst_y,subst_C,pow_one]
  unfold arc
  congr 2
  ring

namespace Input
variable (h : Input P Q R β J) (hp : Level (dir 1 2) P 48)
include h hp

omit [CharZero K] [IsAlgClosed K] h in
theorem slope_shift (ho : (faceCol (dir 1 2) 96 P).rootMultiplicity a = 24) :
    (faceCol (dir 1 2) 96 (subst (x K) (shiftY 2 a) P)).rootMultiplicity 0 = 24 := by
  have hn : faceCol (dir 1 2) 96 P ≠ 0 := fun hh => by simp [hh] at ho
  have hb : Bound (dir 1 2) P 96 := hp
  have hh := hb.subst (bound_x K _) (bound_shiftY (n := 2) (by decide) a)
  rw [faceCol,← hh.border_reindex,reindex_shear (by decide),border_center,hb.border_reindex]
  change ((faceCol (dir 1 2) 96 P).comp (X+C a)).rootMultiplicity 0 = _
  rw [order_comp hn (by simp),eval_add,eval_X,eval_C,zero_add,ho]

theorem window (ho : (faceCol (dir 1 2) 96 P).rootMultiplicity a = 24) :
    ∃ b c, Window P Q a b c := by
  have h₂ := h.shift (n := 2) (by decide) (by decide) a
  have hp₂ : Bound (dir 1 2) (subst (x K) (shiftY 2 a) P) 96 :=
    hp.subst (bound_x K _) (bound_shiftY (by decide) a)
  obtain ⟨b,hb,hb'⟩ := h₂.diagonal_group hp₂ (slope_shift hp ho)
  obtain ⟨hd,hd'⟩ := hb'.translate hb (n := 1) (by decide) (by decide)
  have h₁ := h₂.shift (n := 1) (by decide) (by decide) b
  have hp₁ := hp₂.subst (bound_x K _) (bound_shiftY (n := 1) (by decide) b)
  obtain ⟨c,hc,hc'⟩ := h₁.horizontal_group hp₁ hd hd'
  obtain ⟨he,he'⟩ := hc'.translate hc (n := 0) (by decide) (by decide)
  have hp₀ := hp₁.subst (bound_x K _) (bound_shiftY (n := 0) (by decide) c)
  simp only [shiftY,pow_zero,mul_one] at he he' hp₀
  refine ⟨b,c,?_⟩
  rw [Window,arc_subst,arc_subst]
  exact (h₁.right_center c).down hp₀ he he'

theorem pair (ho : (faceCol (dir 1 2) 96 P).rootMultiplicity a = 24) :
    ∃ b c d e s, d ≠ a ∧ Window P Q a b c ∧ Window P Q d e s := by
  have hn : faceCol (dir 1 2) 96 P ≠ 0 := fun hh => by simp [hh] at ho
  let f := (faceCol (dir 1 2) 96 P).comp (X+C a)
  have hd : f.natDegree = 48 := by
    unfold f
    rw [natDegree_comp,natDegree_X_add_C,mul_one]
    exact hp.faceCol_degree h.guide.2.vertex (by decide) (by decide)
  have hz (z : K) : f.rootMultiplicity z =
      (faceCol (dir 1 2) 96 P).rootMultiplicity (z+a) := by
    unfold f
    rw [order_comp hn (by simp),eval_add,eval_X,eval_C]
  have hf : f ≠ 0 := fun he => by simp [he] at hd
  have hg : Gaps 1 f := fun _ _ _ _ _ => by omega
  obtain ⟨z,hz',hu,hv⟩ := hg.order_at_zero hf (by rw [hz,zero_add,ho,hd]; decide)
  rw [hz,zero_add,ho,hz] at hv
  rw [hz] at hu
  have hs : 24 ∣ (faceCol (dir 1 2) 96 P).rootMultiplicity (z+a) :=
    h.right.orders (by decide) (by decide)
      (top_of_mem (show Bound (dir 1 2) P 96 from hp) h.guide.2.vertex (by norm_num [wt_idx])) _
  obtain ⟨b,c,hb⟩ := h.window hp ho
  obtain ⟨e,s,he⟩ := h.window hp (a := z+a) (by omega)
  exact ⟨b,c,z+a,e,s,by simpa using hz',hb,he⟩

end Input

end J2.ThreeNinetyOne.Eleven
