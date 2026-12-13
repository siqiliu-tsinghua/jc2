module

public import J2.Residue.Reverse
public import J2.Local.Translate

/-! # A zero residue survives the polynomial shifts used to resolve a chart -/

@[expose] public section
noncomputable section
namespace J2.Residue

variable {K : Type*} [Field K] {P Q U V B R : Plane K} {r s c k m N i n a : ℕ}

def Value (P Q : Plane K) (m N i : ℕ) (v : K) : Prop :=
  ∃ B R, Piece P Q B R m N ∧ border B = Polynomial.X^m ∧ entry R i (m-1) = v

theorem Value.shift {v : K} (h : Value P Q m N i v) (hm : 0 < m) (ha : 0 < a) (z : K) :
    Value (subst (x K) (shiftY a z) P) (subst (x K) (shiftY a z) Q) m N i v := by
  obtain ⟨B,R,hw,hb,hr⟩ := h
  obtain ⟨V,H,Z,T,hc,hp,hq⟩ := hw.data
  let t := subst (x K) (shiftY a z)
  have he (W : Plane K) : border (t W) = border W := by
    unfold t
    rw [border_subst]; simp [shiftY,ha.ne']
  have ht {W : Plane K} {l : ℕ} (hh : Bound (axis 1) W l) : slice (t W) l = slice W l := by
    unfold t
    rw [show shiftY a z = moveY (-(Polynomial.C z*Polynomial.X^a))
      by simp [moveY,shiftY],hh.slice_moveY]
  have hv := bound_shiftY (w := axis 1) (n := a) (by simp [axis]) z
  refine ⟨t B,t R,⟨⟨hw.monic.bound.subst (bound_x _ _) hv,
    (ht hw.monic.bound).trans hw.monic.top⟩,hw.low.subst (bound_x _ _) hv,
    t V,t H,t Z,t T,by rwa [he,he],?_,?_⟩,(he _).trans hb,?_⟩
  · simp [t,hp]
  · simp [t,hq]
  · have hR : Bound (axis 1) R (↑(m-1:ℕ)) := by rw [Nat.cast_sub hm,Nat.cast_one]; exact hw.low
    rw [← slice_coeff,ht hR,slice_coeff,hr]

theorem Value.shifts {v : K} (h : Value P Q m N i v) (hm : 0 < m)
    (path : Shifts r s c k P Q U V) : Value U V m N i v := by
  induction path with
  | refl => exact h
  | push _ tie _ _ _ ih => exact ih.shift hm tie.ap _

def Vanishes (P Q : Plane K) (m N i : ℕ) : Prop := Value P Q m N i 0

theorem Vanishes.shift (h : Vanishes P Q m N i) (hm : 0 < m) (ha : 0 < a) (z : K) :
    Vanishes (subst (x K) (shiftY a z) P) (subst (x K) (shiftY a z) Q) m N i :=
  Value.shift h hm ha z

theorem Vanishes.padded (h : Vanishes P (x K^n*Q) m N i) (hm : 0 < m)
    (path : Shifts r s c k P Q U V) : Vanishes U (x K^n*V) m N i := by
  induction path with
  | refl => exact h
  | push _ tie _ _ _ ih =>
    have ht := ih.shift hm tie.ap
    simpa only [map_mul,map_pow,subst_x] using ht _

theorem Vanishes.shifts (h : Vanishes P Q m N i) (hm : 0 < m)
    (path : Shifts r s c k P Q U V) : Vanishes U V m N i := Value.shifts h hm path

end J2.Residue
