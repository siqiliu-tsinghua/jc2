module

public import J2.Cover.Input
public import J2.Cover.Return
public import J2.Parabolic.Pole

/-!
# The three translations before the integer fourth slope

The ramification index is four. The linear term will be absorbed by
a translation of the first coordinate, the next two by a quartic in it.
-/

@[expose] public section
noncomputable section
namespace J2.OneFiftySix
open MvPolynomial Cover Residue

variable {K : Type*} [Field K] {P Q H U V : Plane K} {e l : ℕ} {a t u v z : K}

def near (a t u v : K) := subst (x K)
  (y K + C a + C t*x K + C u*x K^2 + C v*x K^3)

def Low (P : Plane K) (e : ℕ) := Bound (inward 4 1) P (-(4*(↑(e*3:ℕ):ℤ)))

def update (l j : ℕ) (t z : K) := if l = j then t+z else t

theorem shift (h : Low P e) (hl : 4 ≤ l) (z : K) :
    Low (subst (x K) (shiftY l z) P) e :=
  h.subst (bound_x _ _) (bound_shiftY (by simp; omega) z)

theorem undo (h : Low (near 0 t u v (subst (x K) (shiftY l z) P)) e) (hl : 0 < l) :
    Low (near 0 (update l 1 t z) (update l 2 u z) (update l 3 v z) P) e := by
  rcases (show l = 1 ∨ l = 2 ∨ l = 3 ∨ 4 ≤ l by omega) with rfl|rfl|rfl|hn
  · simpa [near,subst_subst,shiftY,update,add_mul,add_comm,add_assoc,add_left_comm] using h
  · simpa [near,subst_subst,shiftY,update,add_mul,add_comm,add_assoc,add_left_comm] using h
  · simpa [near,subst_subst,shiftY,update,add_mul,add_comm,add_assoc,add_left_comm] using h
  · have he : subst (x K) (shiftY l (-z)) (near 0 t u v (subst (x K) (shiftY l z) P)) =
        near 0 t u v P := by
      simp only [near,shiftY,subst_subst,map_add,map_mul,map_pow,subst_x,subst_y,subst_C]
      congr 2
      rw [map_neg]
      ring
    have hh := shift h hn (-z)
    rw [he] at hh
    simpa [update,show l ≠ 1 by omega,show l ≠ 2 by omega,show l ≠ 3 by omega] using hh

theorem shifts (h : Shifts 2 3 9 3 P Q U V) (hp : Low (near 0 t u v U) 2)
    (hq : Low (near 0 t u v V) 3) :
    ∃ t u v : K, Low (near 0 t u v P) 2 ∧ Low (near 0 t u v Q) 3 := by
  induction h generalizing t u v with
  | refl => exact ⟨_,_,_,hp,hq⟩
  | push _ tie _ _ _ ih => exact ih (undo hp tie.ap) (undo hq tie.ap)

structure Piece (P : Plane K) (e : ℕ) (a t u v : K) : Prop where
  cyclic : Cyclic P 4 (e*13)
  start : Starts (near a t u v P) (e*3)
  low : Low (near a t u v P) e

theorem input [CharZero K] [IsAlgClosed K] (h : Branch P Q H z 52 2 3 39 13 13 4 13 9 3) :
    ∃ (U V : Plane K) (a t u v J : K), a ≠ 0 ∧ J ≠ 0 ∧ Piece U 2 a t u v ∧
      Piece V 3 a t u v ∧ localJac 26 39 U V = C J*x K^56 := by
  obtain ⟨U,V,J,hu⟩ := Cover.input h (by decide) rfl (by decide) (by decide)
    (by norm_num; intro r h₁ h₂; omega)
  obtain ⟨a,ha,hₐ⟩ := h.col_lift
  have hc := hu.chart (z := a) ((GD.unit_order h.col_ne _).trans hₐ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨U',V',path,_,tie⟩ := hc.forced (by decide +kernel) (a := 4) (b := 1)
    (by decide) (by decide)
  have hi : near (0:K) 0 0 0 = AlgHom.id K (Plane K) := by
    ext i
    fin_cases i <;> simp [near]
  obtain ⟨t,u,v,h₁,h₂⟩ := shifts path (t := 0) (u := 0) (v := 0)
    (by rw [hi]; exact tie.first) (by rw [hi]; exact tie.second)
  have he (W : Plane K) : near 0 t u v (center a W) = near a t u v W := by
    simp only [near,center,subst_subst,map_add,subst_x,subst_y,subst_C,map_zero,add_zero]
    congr 2
    ring
  rw [he] at h₁ h₂
  refine ⟨U,V,a,t,u,v,J,ha,hu.axis.jn,⟨⟨hu.left,hu.first⟩,?_,h₁⟩,
    ⟨⟨hu.right,hu.second⟩,?_,h₂⟩,hu.axis.equation⟩
  · rw [← he]; exact hc.first.shift (by simp)
  · rw [← he]; exact hc.second.shift (by simp)

end J2.OneFiftySix
