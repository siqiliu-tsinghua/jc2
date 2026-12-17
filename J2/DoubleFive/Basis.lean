module

public import J2.DoubleFive.Slot

/-! # Admissible monomials and the two corrections at the light root -/

@[expose] public section
noncomputable section
namespace J2.DoubleFive
open MvPolynomial OneForty

variable {K : Type*} [Field K] {P : Plane K} {e i n : ℕ}

def part (a b d : K) : ℕ → Plane K
  | 0 => 1
  | 1 => y K
  | 2 => y K-C d*x K^3
  | _ => y K^2 - (C a*x K+C b*x K^2)*y K + C (a*d)*x K^4

def core (a b d : K) (e i n : ℕ) :=
  part a b d (mode e i n) * quad a b d ^ level e i n

def term (a b d : K) (e i n : ℕ) := x K^i * core a b d e i n

variable (a b d : K)

private theorem one_bound (w : Weight) : Bound w (1:Plane K) 0 := by
  simpa only [map_one] using bound_C w (1:K)

theorem top_quad : Bound (dir 1 2) (quad a b d) 4 := by
  have hx := bound_x K (dir 1 2)
  have hy := bound_y K (dir 1 2)
  have hh : Bound (dir 1 2) (1+C a*x K+C b*x K^2) 2 :=
    (((one_bound _).mono (by decide)).add ((hx.C_mul _).mono (by decide))).add ((hx.pow 2).C_mul _)
  exact ((hy.pow 2).sub (hh.mul hy)).add (((hx.pow 3).C_mul _).mono (by decide))

theorem top_part (j : ℕ) : Bound (dir 1 2) (part a b d j) (topWeight j) := by
  have hx := bound_x K (dir 1 2)
  have hy := bound_y K (dir 1 2)
  match j with
  | 0 => exact one_bound _
  | 1 => exact hy
  | 2 => exact (hy.mono (by decide : dir 1 2 1 ≤ 3)).sub ((hx.pow 3).C_mul _)
  | j+3 =>
    have hh : Bound (dir 1 2) (C a*x K+C b*x K^2) 2 :=
      ((hx.C_mul _).mono (by decide)).add ((hx.pow 2).C_mul _)
    exact ((hy.pow 2).sub (hh.mul hy)).add ((hx.pow 4).C_mul _)

theorem heavy_quad : Bound (inward 3 1) (near 1 a b (quad a b d)) (-3) := by
  have he : near 1 a b (quad a b d) = (y K+1+C a*x K+C b*x K^2)*y K + C d*x K^3 := by
    simp only [near,quad,map_add,map_sub,map_mul,map_one,map_pow,subst_y,subst_x,subst_C]
    ring
  rw [he]
  have hz : Bound (inward 3 1) (y K+1+C a*x K+C b*x K^2) 0 := by
    intro m _
    rw [wt_inward]; omega
  exact (hz.mul (bound_y _ _)).add (((bound_x _ _).pow 3).C_mul _)

theorem light_quad : Bound (inward 15 4)
    (subst (x K) (shiftY 3 d) (quad a b d)) (-15) := by
  have he : subst (x K) (shiftY 3 d) (quad a b d) =
      shiftY 3 d ^ 2 - y K - (C a*x K+C b*x K^2)*shiftY 3 d := by
    simp only [quad,map_add,map_sub,map_mul,map_one,map_pow,subst_y,subst_x,subst_C,shiftY]
    ring
  rw [he]
  have hx := bound_x K (inward 15 4)
  have hy := bound_y K (inward 15 4)
  have hz : Bound (inward 15 4) (shiftY 3 d) (-12) :=
    (hy.mono (by decide : _ ≤ -12)).add ((hx.pow 3).C_mul _)
  have hh : Bound (inward 15 4) (C a*x K+C b*x K^2) (-4) :=
    (hx.C_mul _).add (((hx.pow 2).C_mul _).mono (by decide))
  exact (((hz.pow 2).mono (by decide : _ ≤ -15)).sub hy).sub ((hh.mul hz).mono (by decide))

theorem light_part (j : ℕ) : Bound (inward 15 4)
    (subst (x K) (shiftY 3 d) (part a b d j)) (-(↑(lightOrder j):ℤ)) := by
  have hx := bound_x K (inward 15 4)
  have hy := bound_y K (inward 15 4)
  have hz : Bound (inward 15 4) (shiftY 3 d) (-12) :=
    (hy.mono (by decide : _ ≤ -12)).add ((hx.pow 3).C_mul _)
  match j with
  | 0 => rw [part,map_one]; exact one_bound _
  | 1 => rw [part,subst_y]; exact hz
  | 2 =>
    rw [part,map_sub,map_mul,map_pow,subst_x,subst_y,subst_C,shiftY,add_sub_cancel_right]
    exact hy
  | j+3 =>
    have he : subst (x K) (shiftY 3 d) (part a b d (j+3)) =
        shiftY 3 d ^ 2 - C a*x K*y K - C b*x K^2*shiftY 3 d := by
      simp only [part,map_add,map_sub,map_mul,map_pow,subst_y,subst_x,subst_C,shiftY]
      ring
    rw [he]
    exact (((hz.pow 2).mono (by decide : _ ≤ -19)).sub ((hx.C_mul _).mul hy)).sub
      ((((hx.pow 2).C_mul _).mul hz).mono (by decide))

theorem Slot.window (h : Slot e i n) (he : e ≤ 6) :
    Window (term a b d e i n) e 1 a b d := by
  obtain ⟨u,v,w⟩ := h.allowed he
  constructor
  · apply (((bound_x _ _).pow i).mul ((top_part a b d _).mul ((top_quad a b d).pow _))).mono
    rw [dir_zero]
    omega
  · rw [term,core,map_mul,map_pow,subst_x,map_mul,map_pow]
    apply (((bound_x _ _).pow i).mul ((light_part a b d _).mul ((light_quad a b d).pow _))).mono
    rw [inward,dir_zero]
    omega
  · have hp : Bound (inward 3 1) (near 1 a b (part a b d (mode e i n))) 0 := by
      intro m _
      rw [wt_inward]; omega
    rw [term,core,near,map_mul,map_pow,subst_x,map_mul,map_pow]
    apply (((bound_x _ _).pow i).mul (hp.mul ((heavy_quad a b d).pow _))).mono
    rw [inward,dir_zero]
    omega

open Polynomial (natDegree_mul natDegree_pow natDegree_X natDegree_X_sub_C monic_X monic_X_sub_C)

theorem core_border (e i n : ℕ) :
    (border (core a b d e i n)).Monic ∧ (border (core a b d e i n)).natDegree = n := by
  have hq : border (quad a b d) = Polynomial.X*(Polynomial.X-Polynomial.C 1) := by
    simp [quad]
    ring
  have hm := monic_X.mul (monic_X_sub_C (1:K))
  have hd : (Polynomial.X*(Polynomial.X-Polynomial.C (1:K))).natDegree = 2 := by
    rw [natDegree_mul monic_X.ne_zero (monic_X_sub_C (1:K)).ne_zero,
      natDegree_X,natDegree_X_sub_C]
  have hx : (Polynomial.X*(Polynomial.X*(Polynomial.X-Polynomial.C (1:K)))^(n/2)).Monic :=
    monic_X.mul (hm.pow _)
  rw [core,map_mul,map_pow,hq,mode,level]
  split
  · rename_i he
    obtain ⟨rfl,rfl,rfl⟩ := he
    simp [part,natDegree_pow]
  split
  · rw [part,map_one,one_mul]
    refine ⟨hm.pow _,?_⟩
    rw [natDegree_pow,hd]
    omega
  have hh : (Polynomial.X*(Polynomial.X*(Polynomial.X-Polynomial.C (1:K)))^(n/2)).natDegree = n := by
    rw [natDegree_mul monic_X.ne_zero (hm.pow _).ne_zero,natDegree_pow,natDegree_X,hd]
    omega
  split <;> simpa [part] using And.intro hx hh

end J2.DoubleFive
