module

public import J2.TwoSeven.Scale

/-! # Removing three free coefficients by affine changes of the outputs -/

@[expose] public section
noncomputable section
namespace J2.TwoSeven
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q : Plane K} {h J d : K} {e : ℕ}
    {A : ValuationSubring K} {l : List ℕ}

def trim (e : ℕ) (P : Plane K) := P - C (entry P e 0)*x K^e
def shear (P Q : Plane K) := Q - C (entry Q 1 14)*(x K^1*P)

theorem Window.trim (g : Window P e h) (he : 0 < e) :
    Window (TwoSeven.trim e P) e h := by
  constructor
  · intro i j hi
    by_contra hn
    rw [TwoSeven.trim,entry_sub,entry_scale,entry_x,g.off hn,ite_eq_right ?_,mul_zero,sub_zero] at hi
    · exact hi rfl
    · unfold Slot at hn
      omega
  · intro i
    rw [TwoSeven.trim,entry_sub,entry_scale,entry_x,g.lead,ite_eq_right (by omega),mul_zero,sub_zero]

theorem Window.shear (g : Window Q 3 h) (p : Window P 2 h) :
    Window (TwoSeven.shear P Q) 3 h := by
  have hs (i j : ℕ) (hn : ¬ Slot 3 i j) : entry (x K^1*P) i j = 0 := by
    cases i with
    | zero => exact entry_x_pow_mul (by decide) _ _
    | succ i =>
      rw [entry_pad]
      exact p.off (by unfold Slot at *; omega)
  constructor
  · intro i j hi
    by_contra hn
    rw [TwoSeven.shear,entry_sub,entry_scale,g.off hn,hs _ _ hn,mul_zero,sub_zero] at hi
    exact hi rfl
  · intro i
    have hh : entry (x K^1*P) i (7*3+i) = 0 := by
      cases i with
      | zero => exact entry_x_pow_mul (by decide) _ _
      | succ i =>
        rw [entry_pad]
        exact p.off (by unfold Slot; omega)
    rw [TwoSeven.shear,entry_sub,entry_scale,g.lead,hh,mul_zero,sub_zero]

theorem Head.trim (g : Head A P e l) (he : 0 < e) :
    Head A (TwoSeven.trim e P) e l := by
  intro i hi
  rw [TwoSeven.trim,entry_sub,entry_scale,entry_x,ite_eq_right (by omega),mul_zero,sub_zero]
  exact g i hi

theorem Head.shear (g : Head A Q 3 l) (P : Plane K) :
    Head A (TwoSeven.shear P Q) 3 l := by
  intro i hi
  rw [TwoSeven.shear,entry_sub,entry_scale,entry_x_pow_mul (by decide : 0 < 1),mul_zero,sub_zero]
  exact g i hi

structure Fixed (P Q : Plane K) : Prop where
  p : entry P 2 0 = 0
  q : entry Q 3 0 = 0
  extra : entry Q 1 14 = 0

theorem trim_zero (e : ℕ) (P : Plane K) : entry (trim e P) e 0 = 0 := by
  rw [trim,entry_sub,entry_scale,entry_x,ite_eq_left ⟨rfl,rfl⟩,mul_one,sub_self]

theorem Point.fix (g : Point A P Q h J d) :
    ∃ U V, Point A U V h J d ∧ Fixed U V := by
  have hv : localJac 2 3 P (shear P Q) = localJac 2 3 P Q := by
    have hx : localJac 2 3 P (x K^1*P) = 0 := by
      rw [pow_one,show (3:ℤ) = 2+1 from rfl,localJac_x_mul,localJac]
      ring
    rw [shear,localJac_sub,localJac_C_mul,hx,mul_zero,sub_zero]
  have he : localJac 2 3 (trim 2 P) (trim 3 (shear P Q)) = localJac 2 3 P (shear P Q) := by
    simp [trim,localJac,radial,x]
    ring
  refine ⟨_,_,⟨⟨g.hp.trim (by decide),(g.hq.shear g.hp).trim (by decide),
    he.trans (hv.trans g.source)⟩,g.left.trim (by decide),(g.right.shear _).trim (by decide)⟩,
    trim_zero _ _,trim_zero _ _,?_⟩
  have hp : entry P 0 14 = 1 := by simpa using g.hp.lead 0
  rw [trim,entry_sub,entry_scale,entry_x,ite_eq_right (by decide),mul_zero,sub_zero,shear,
    entry_sub,entry_scale,show entry (x K^1*P) 1 14 = _ from entry_pad P 0 14 1,hp,mul_one,sub_self]

theorem Fixed.scale (g : Fixed P Q) (s : K) :
    Fixed (TwoSeven.scale s 1 2 P) (TwoSeven.scale s 1 3 Q) := by
  constructor <;> simp [scale_entry,g.p,g.q,g.extra]

end J2.TwoSeven
