module

public import J2.Fourteen360.Projection

/-! # The cubic light coordinate under inversion -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open MvPolynomial Residue Cluster
open Five357 (disc quad line push Pull)

variable {K : Type*} [Field K] {P Q A B M N : Plane K} {J δ c : K} {n : ℕ}

variable {E : ℕ}
open Five357 (line_quad line_injective)

def undoY (β a b c : K) := y K + C β - C a*x K - C b*x K^2 - C c*x K^3
def revY (β a b c : K) := x K^2*y K + C β*x K^3 - C a*x K^2 - C b*x K - C c

private theorem rev_Y (β a b c : K) :
    reindex (dir 1 1) 3 1 (undoY β a b c) = revY β a b c := by
  have h (i j : ℕ) (c : K) := reindex_xy (dir 1 1) 3 i j c
  have h₀ := h 0 1 1
  have h₁ := h 0 0 β
  have h₂ := h 1 0 a
  have h₃ := h 2 0 b
  have h₄ := h 3 0 c
  norm_num at h₀ h₁ h₂ h₃ h₄
  rw [undoY,map_sub,map_sub,map_sub,map_add,h₀,h₁,h₂,h₃,h₄,revY]

private theorem undo_Y (P : Plane K) (β a b c : K) :
    subst (x K) (undoY β a b c) (subst (x K) (lightY β a b c) P) = P := by
  simp only [subst_subst,subst_x,lightY,map_add,map_sub,map_mul,map_pow,subst_C,subst_y]
  rw [show undoY β a b c-C β+C a*x K+C b*x K^2+C c*x K^3 = y K by unfold undoY; ring]
  simp

private theorem light_side (hp : Bound (dir 1 1) P (↑(2*E:ℕ))) (β a b c : K) :
    Bound (dir 1 3) (subst (x K) (lightY β a b c) P) (↑(6*E:ℕ)) := by
  have hh : Bound (dir 3 3) P (↑(6*E:ℕ)) := by
    intro m hm
    have := hp _ hm
    rw [wt_dir] at this ⊢
    omega
  have hx := bound_x K (dir 1 3)
  have ht : Bound (dir 1 3) (lightY β a b c) 3 :=
    ((((bound_y _ _).sub ((bound_C _ _).mono (by decide))).add
      ((hx.C_mul a).mono (by decide))).add (((hx.pow 2).C_mul b).mono (by decide))).add
      (((hx.pow 3).C_mul c).mono (by decide))
  exact hh.subst (hx.mono (by decide)) ht

private theorem reverse_light (hp : Bound (dir 1 1) P (↑(2*E:ℕ))) (β a b c : K) :
    x K^(4*E) * invert 1 (2*E) P =
      subst (x K) (revY β a b c)
        (reindex (dir 1 3) (↑(6*E:ℕ)) 1 (subst (x K) (lightY β a b c) P)) := by
  have hx := bound_x K (dir 1 1)
  have hy : Bound (dir 1 1) (undoY β a b c) (dir 1 3 1) :=
    (((((bound_y _ _).mono (by decide)).add ((bound_C _ _).mono (by decide))).sub
      ((hx.C_mul a).mono (by decide))).sub (((hx.pow 2).C_mul b).mono (by decide))).sub
      (((hx.pow 3).C_mul c).mono (by decide))
  have ht : reindex (dir 1 1) (dir 1 3 0) 1 (x K) = 1 := by
    simpa using reindex_xy (dir 1 1) 1 1 0 (1 : K)
  have hh := (light_side hp β a b c).reindex_subst hx hy ht
  rw [undo_Y,dir_one,rev_Y,hp.reindex_raise (by omega),
    show (↑(6*E:ℕ)-(↑(2*E:ℕ):ℤ)).toNat = 4*E by omega] at hh
  simpa [invert] using hh

def projected (δ β a b c : K) :=
  y K * quad δ^2 + C β * quad δ^3 - C a*x K*quad δ^2 - C b*x K^2*quad δ - C c*x K^3

theorem homogeneous (h : Pull E δ P A) (hp : Bound (dir 1 1) P (↑(2*E:ℕ))) (β a b c : K) :
    quad δ^(5*E)*A =
      ∑ m ∈ (subst (x K) (lightY β a b c) P).support,
        C ((subst (x K) (lightY β a b c) P).coeff m) *
          (x K^(m 0)*projected δ β a b c^(m 1)*quad δ^(6*E-(m 0+3*m 1))) := by
  let N := subst (x K) (lightY β a b c) P
  let X := x K*disc δ
  have hp' : Bound (dir 1 3) N (↑(6*E:ℕ)) := light_side hp β a b c
  have ht := congrArg (push δ) (reverse_light hp β a b c)
  rw [map_mul,map_pow,← h,push,subst_x,subst_subst,subst_x] at ht
  let W := subst X (y K) (revY β a b c)
  have hw : Five357.line K (projected δ β a b c) = x K^3 * W := by
    unfold W X projected revY
    simp only [map_sub,map_add,map_mul,map_pow,line_quad,subst_x,subst_y,subst_C,
      show Five357.line K (y K) = x K*y K from subst_y _ _,
      show Five357.line K (x K) = x K from subst_x _ _,
      show ∀ c : K, Five357.line K (C c) = C c from fun c => subst_C _ _ _]
    ring
  apply line_injective
  have hh : Five357.line K (quad δ^(5*E)*A) =
      x K^(6*E)*subst X W (reindex (dir 1 3) (↑(6*E:ℕ)) 1 N) := by
    rw [map_mul,map_pow,line_quad]
    unfold W X N
    rw [← ht]
    rw [mul_pow,← pow_mul,show 2*(5*E) = 6*E+4*E by omega,
      show 5*E = 4*E+E by omega,pow_add,pow_add,mul_pow]
    ring
  rw [hh,map_sum]
  conv_lhs => rw [N.as_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hi := hp' _ hm
  rw [wt_dir] at hi
  have hl : m 0+3*m 1 ≤ 6*E := by omega
  simp only [reindex_term,wt_dir,show (↑(6*E:ℕ)-((m 0:ℤ)*1+m 1*3)).toNat =
    6*E-(m 0+3*m 1) by omega,map_mul,map_pow,subst_x,subst_y,subst_C,line_quad,hw,
    show Five357.line K (x K) = x K from subst_x _ _,
    show ∀ c : K, Five357.line K (C c) = C c from fun c => subst_C _ _ _]
  unfold X N
  rw [show x K^(6*E) = x K^(m 0+3*m 1)*x K^(6*E-(m 0+3*m 1)) by
    rw [← pow_add,Nat.add_sub_of_le hl]]
  simp only [mul_pow,pow_add,pow_mul]
  ring

end J2.Fourteen360
