module

public import J2.Five357.Weight
public import J2.Transfer.Swap

/-! # The light coordinate in the homogeneous quadratic transform -/

@[expose] public section
noncomputable section
namespace J2.Five357
open MvPolynomial Residue

variable {K : Type*} [Field K] {P A : Plane K} {E : ℕ} {β a b δ : K}

def undoY (β a b : K) := y K + C β - C a*x K - C b*x K^2
def revY (β a b : K) := x K*y K + C β*x K^2 - C a*x K - C b

private theorem rev_Y (β a b : K) :
    reindex (dir 1 1) 2 1 (undoY β a b) = revY β a b := by
  have h (i j : ℕ) (c : K) := reindex_xy (dir 1 1) 2 i j c
  have h₀ := h 0 1 1
  have h₁ := h 0 0 β
  have h₂ := h 1 0 a
  have h₃ := h 2 0 b
  norm_num at h₀ h₁ h₂ h₃
  rw [undoY,map_sub,map_sub,map_add,h₀,h₁,h₂,h₃,revY]

private theorem undo_Y (P : Plane K) (β a b : K) :
    subst (x K) (undoY β a b) (subst (x K) (lightY β a b) P) = P := by
  simp only [subst_subst,subst_x,lightY,map_add,map_sub,map_mul,map_pow,subst_C,subst_y]
  rw [show undoY β a b-C β+C a*x K+C b*x K^2 = y K by unfold undoY; ring]
  simp

private theorem light_side (hp : Bound (dir 1 1) P (↑(2*E:ℕ))) (β a b : K) :
    Bound (dir 1 2) (subst (x K) (lightY β a b) P) (↑(4*E:ℕ)) := by
  have hh : Bound (dir 2 2) P (↑(4*E:ℕ)) := by
    intro m hm
    have := hp _ hm
    rw [wt_dir] at this ⊢
    omega
  have hx := bound_x K (dir 1 2)
  have ht : Bound (dir 1 2) (lightY β a b) 2 :=
    (((bound_y _ _).sub ((bound_C _ _).mono (by decide))).add
      ((hx.C_mul a).mono (by decide))).add (((hx.pow 2).C_mul b).mono (by decide))
  exact hh.subst (hx.mono (by decide)) ht

private theorem reverse_light (hp : Bound (dir 1 1) P (↑(2*E:ℕ))) (β a b : K) :
    x K^(2*E) * invert 1 (2*E) P =
      subst (x K) (revY β a b)
        (reindex (dir 1 2) (↑(4*E:ℕ)) 1 (subst (x K) (lightY β a b) P)) := by
  have hx := bound_x K (dir 1 1)
  have hy : Bound (dir 1 1) (undoY β a b) (dir 1 2 1) :=
    ((((bound_y _ _).mono (by decide)).add ((bound_C _ _).mono (by decide))).sub
      ((hx.C_mul a).mono (by decide))).sub (((hx.pow 2).C_mul b).mono (by decide))
  have ht : reindex (dir 1 1) (dir 1 2 0) 1 (x K) = 1 := by
    simpa using reindex_xy (dir 1 1) 1 1 0 (1 : K)
  have hh := (light_side hp β a b).reindex_subst hx hy ht
  rw [undo_Y,dir_one,rev_Y,hp.reindex_raise (by omega),
    show (↑(4*E:ℕ)-(↑(2*E:ℕ):ℤ)).toNat = 2*E by omega] at hh
  simpa [invert] using hh

def projected (δ β a b : K) :=
  y K * quad δ + C β * quad δ^2 - C a*x K*quad δ - C b*x K^2

theorem Pull.light (h : Pull E δ P A) (hp : Bound (dir 1 1) P (↑(2*E:ℕ))) (β a b : K) :
    quad δ^(3*E)*A =
      ∑ m ∈ (subst (x K) (lightY β a b) P).support,
        C ((subst (x K) (lightY β a b) P).coeff m) *
          (x K^(m 0)*projected δ β a b^(m 1)*quad δ^(4*E-(m 0+2*m 1))) := by
  let N := subst (x K) (lightY β a b) P
  let X := x K*disc δ
  have hp' : Bound (dir 1 2) N (↑(4*E:ℕ)) := light_side hp β a b
  have ht := congrArg (push δ) (reverse_light hp β a b)
  rw [map_mul,map_pow,← h,push,subst_x,subst_subst,subst_x] at ht
  let W := subst X (y K) (revY β a b)
  have hw : line K (projected δ β a b) = x K^2 * W := by
    unfold W X projected revY
    simp only [map_sub,map_add,map_mul,map_pow,line_quad,subst_x,subst_y,subst_C,
      show line K (y K) = x K*y K from subst_y _ _,
      show line K (x K) = x K from subst_x _ _,
      show ∀ c : K, line K (C c) = C c from fun c => subst_C _ _ _]
    ring
  apply line_injective
  have hh : line K (quad δ^(3*E)*A) =
      x K^(4*E)*subst X W (reindex (dir 1 2) (↑(4*E:ℕ)) 1 N) := by
    rw [map_mul,map_pow,line_quad]
    unfold W X N
    rw [← ht]
    simp only [mul_pow,← pow_mul,show 3*E = E+2*E by omega,
      show 4*E = 2*E+2*E by omega,pow_add]
    ring
  rw [hh,map_sum]
  conv_lhs => rw [N.as_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hi := hp' _ hm
  rw [wt_dir] at hi
  have hl : m 0+2*m 1 ≤ 4*E := by omega
  simp only [reindex_term,wt_dir,show (↑(4*E:ℕ)-((m 0:ℤ)*1+m 1*2)).toNat =
    4*E-(m 0+2*m 1) by omega,map_mul,map_pow,subst_x,subst_y,subst_C,line_quad,hw,
    show line K (x K) = x K from subst_x _ _,
    show ∀ c : K, line K (C c) = C c from fun c => subst_C _ _ _]
  unfold X N
  rw [show x K^(4*E) = x K^(m 0+2*m 1)*x K^(4*E-(m 0+2*m 1)) by
    rw [← pow_add,Nat.add_sub_of_le hl]]
  simp only [mul_pow,pow_add,pow_mul]
  ring

end J2.Five357
