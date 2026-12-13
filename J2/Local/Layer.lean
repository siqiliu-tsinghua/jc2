module

public import J2.Local.Critical
public import J2.Univariate.Clearing

/-!
# Keeping track of leading rows in the local chart

For an external power E, the level of the leading row in direction
(a,b) is bE plus the (−b,−a)-weight. A simultaneous increase of E and
of the X-exponent leaves this level and the row polynomial unchanged.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K} {a b E F A B : ℤ}
  {f g : Polynomial K}

structure Layer (a b E : ℤ) (P : Plane K) (A : ℤ) (f : Polynomial K) : Prop where
  top : Top (inward a b) P (A-b*E)
  row : col (face (inward a b) (A-b*E) P) = f

theorem layer_of_top {d : ℤ} (h : Top (inward a b) P d) (E : ℤ) :
    Layer a b E P (b*E+d) (col (face (inward a b) d P)) := by
  constructor <;> rw [add_sub_cancel_left]
  exact h

theorem layer_exists (a b E : ℤ) (hp : P ≠ 0) :
    ∃ A f, Layer a b E P A f := by
  obtain ⟨d,hd⟩ := top_exists (inward a b) hp
  exact ⟨_,_,layer_of_top hd E⟩

theorem Layer.ne (h : Layer a b E P A f) (hb : 0 < b) : f ≠ 0 := by
  rw [← h.row]
  exact profile_ne (homogeneous_face _ _ _) (by decide : (1:Fin 2) ≠ 0)
    (by rw [inward_zero]; omega) h.top.ne

theorem Layer.mul (h : Layer a b E P A f) (k : Layer a b F Q B g) :
    Layer a b (E+F) (P*Q) (A+B) (f*g) := by
  have he : A+B-b*(E+F) = A-b*E + (B-b*F) := by ring
  constructor
  · rw [he]; exact h.top.mul k.top
  · rw [he,h.top.bound.face_mul k.top.bound,map_mul,h.row,k.row]

theorem Layer.pow (h : Layer a b E P A f) (r : ℕ) :
    Layer a b (r*E) (P^r) (r*A) (f^r) := by
  have he : r*A-b*(r*E) = (r:ℤ)*(A-b*E) := by ring
  constructor
  · rw [he]; exact h.top.pow r
  · rw [he,h.top.bound.face_pow,map_pow,h.row]

theorem Layer.C_mul (h : Layer a b E P A f) {c : K} (hc : c ≠ 0) :
    Layer a b E (C c*P) A (Polynomial.C c*f) :=
  ⟨h.top.C_mul hc,by rw [face_C_mul,map_mul,col_C,h.row]⟩

theorem layer_x_pow (a b : ℤ) (k : ℕ) :
    Layer a b k (x K^k) 0 1 := by
  have h := (isWeightedHomogeneous_X K (inward a b) 0).pow k
  rw [nsmul_eq_mul,inward_zero,show (k:ℤ)* -b = 0-b*k by ring] at h
  exact ⟨top_of_homogeneous h (pow_ne_zero _ (X_ne_zero _)),
    by rw [h.weightedHomogeneousComponent_same,map_pow,col_x,one_pow]⟩

theorem Layer.pad (h : Layer a b E P A f) {L : ℤ} (hle : E ≤ L) :
    Layer a b L (x K^(L-E).toNat*P) A f := by
  have hh := (layer_x_pow a b (L-E).toNat).mul h
  rwa [Int.toNat_of_nonneg (sub_nonneg.mpr hle),sub_add_cancel,zero_add,one_mul] at hh

theorem Layer.drop (h : Layer a b E P A f) (k : Layer a b E Q A f) (hb : 0 < b) :
    Bound (inward a b) (P-Q) (A-b*E-1) := by
  apply (h.top.bound.sub k.top.bound).drop
  rw [map_sub,sub_eq_zero]
  exact profile_injective (homogeneous_face _ _ _) (homogeneous_face _ _ _)
    (by decide : (1:Fin 2) ≠ 0) (by rw [inward_zero]; omega) (h.row.trans k.row.symm)

theorem Layer.congruence (h : Layer a b E P A f) (hb : 0 < b) :
    b ∣ A + a*f.natDegree := by
  have htop := profile_top (homogeneous_face _ _ _) (by decide : (1:Fin 2) ≠ 0)
    (by rw [inward_zero]; omega) h.top.ne
  obtain ⟨m,hm,he⟩ := htop.realized
  have h₁ := (mem_face_iff.mp hm).2
  rw [wt_inward] at h₁
  rw [wt_axis,show profile 1 _ = f from h.row] at he
  refine ⟨E - m 0,?_⟩
  rw [← he]
  linear_combination -h₁

theorem Layer.jac_bound (h : Layer a b E P A f) (k : Layer a b F Q B g) :
    Bound (inward a b) (localJac E F P Q) (A+B+a-b*(E+F)) := by
  have he := h.top.bound.localJac k.top.bound E F
  rwa [inward_one,show A-b*E+(B-b*F)- -a = A+B+a-b*(E+F) by ring] at he

theorem col_radial {R : ℤ} (hp : IsWeightedHomogeneous (inward a b) P R) (E : ℤ) :
    (b:Polynomial K)*col (radial E P) =
      ((b*E+R:ℤ):Polynomial K)*col P +
        (a:Polynomial K)*Polynomial.X*Polynomial.derivative (col P) := by
  have he := congrArg col (euler hp)
  simp only [inward_zero,inward_one,Int.cast_neg,map_add,map_mul,map_neg,map_intCast,col_x,
    col_y,col_deriv,one_mul] at he
  rw [radial,map_sub,map_mul,map_mul,col_x,map_intCast,Int.cast_add,Int.cast_mul]
  linear_combination he

theorem Layer.bracket (h : Layer a b E P A f) (k : Layer a b F Q B g) :
    (A:Polynomial K)*f*Polynomial.derivative g - (B:Polynomial K)*g*Polynomial.derivative f =
      (b:Polynomial K)*col (face (inward a b) (A+B+a-b*(E+F)) (localJac E F P Q)) := by
  have he : A+B+a-b*(E+F) = A-b*E+(B-b*F)-inward a b 1 := by rw [inward_one]; ring
  rw [he,h.top.bound.face_localJac k.top.bound,localJac,map_sub,map_mul,map_mul,
    col_deriv,col_deriv,mul_sub,← mul_assoc,mul_left_comm (b:Polynomial K),
    col_radial (homogeneous_face _ _ _),col_radial (homogeneous_face _ _ _),h.row,k.row,
    add_sub_cancel,add_sub_cancel]
  ring

end J2
