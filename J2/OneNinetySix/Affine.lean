module

public import J2.OneNinetySix.Scale
public import J2.TwoSeven.Affine

/-! # The three output translations in the 4,7 chart -/

@[expose] public section
noncomputable section
namespace J2.OneNinetySix
open MvPolynomial Residue
open TwoSeven (trim trim_zero)

variable {K : Type*} [Field K] {P Q : Plane K} {c d t D E J : K} {e : ℕ}

def shear (P Q : Plane K) := Q - C (entry Q 3 4)*(x K^3*P)

structure Fixed (P Q : Plane K) : Prop where
  p : entry P 4 0 = 0
  q : entry Q 7 0 = 0
  extra : entry Q 3 4 = 0

theorem trim_read (P : Plane K) {i j : ℕ} (he : i ≠ e) : entry (trim e P) i j = entry P i j := by
  rw [trim,entry_sub,entry_scale,entry_x,ite_eq_right (by omega),mul_zero,sub_zero]

theorem shear_read (P Q : Plane K) (j : ℕ) : entry (shear P Q) 0 j = entry Q 0 j := by
  rw [shear,entry_sub,entry_scale,entry_x_pow_mul (by decide),mul_zero,sub_zero]

theorem Shape.trimmed (g : Shape P e c d) (he : 0 < e) : Shape (trim e P) e c d := by
  refine ⟨g.degree.sub ?_,?_,by rw [trim_read _ he.ne]; exact g.lead⟩
  · simpa [ordinary] using ((bound_x ordinary (K := K)).pow e).C_mul (entry P e 0)
  · rw [trim,map_sub,map_mul,subst_C,map_pow,subst_x]
    exact g.reg.sub (by simpa using ((bound_x (inward 4 1) (K := K)).pow e).C_mul (entry P e 0))

theorem Shape.sheared (g : Shape Q 7 c d) (f : Shape P 4 c d) : Shape (shear P Q) 7 c d := by
  refine ⟨g.degree.sub ?_,?_,by rw [shear_read]; exact g.lead⟩
  · exact (((bound_x _ _).pow 3).mul f.degree).C_mul _
  · rw [shear,map_sub,map_mul,subst_C,map_mul,map_pow,subst_x]
    exact g.reg.sub ((((bound_x _ _).pow 3).mul f.reg).C_mul _)

theorem Fixed.scale (g : Fixed P Q) (s : K) :
    Fixed (dilate s 1 1 P) (dilate s 1 1 Q) := by
  constructor <;> simp [entry_dilate,g.p,g.q,g.extra]

theorem Setup.fix (g : Setup P Q c d t D E J) :
    ∃ U V, Setup U V c d t D E J ∧ Fixed U V := by
  have hv : localJac 4 7 P (shear P Q) = localJac 4 7 P Q := by
    have hx : localJac 4 7 P (x K^3*P) = 0 := by
      simp [localJac,radial,x]
      ring
    rw [shear,localJac_sub,localJac_C_mul,hx,mul_zero,sub_zero]
  have he : localJac 4 7 (trim 4 P) (trim 7 (shear P Q)) = localJac 4 7 P (shear P Q) := by
    simp [trim,localJac,radial,x]
    ring
  refine ⟨_,_,⟨⟨⟨⟨g.left.trimmed (by decide),(g.right.sheared g.left).trimmed (by decide),
    he.trans (hv.trans g.source)⟩,g.jn,g.en⟩,?_,?_⟩,?_⟩,trim_zero _ _,trim_zero _ _,?_⟩
  · rw [trim_read _ (by decide),g.p]
  · rw [trim_read _ (by decide),shear_read,g.q]
  · rw [trim_read _ (by decide),g.next]
  · rw [trim_read _ (by decide),shear,entry_sub,entry_scale,
      show (3:ℕ) = 0 + 3 by rfl,entry_pad,g.p,mul_one,sub_self]

end J2.OneNinetySix
