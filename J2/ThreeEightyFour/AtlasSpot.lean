module

public import J2.ThreeEightyFour.AtlasQuartic
import J2.Residue.Terminal
import J2.Univariate.Change

/-! # A local parameter and a transverse coordinate at a point of the border -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

variable {ω : Weight}

theorem border_at (hh : border H = 0) (T P : Plane K) :
    border (subst H T P) = (border P).comp (border T) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add,map_add,map_add,Polynomial.add_comp,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp,Polynomial.mul_comp]
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl
    · simp [← show x K = X 0 from rfl,hh]
    · simp [← show y K = X 1 from rfl]

structure Spot (ω : Weight) (H T : Plane K) (c : K) : Prop where
  neg : ω 0 < 0
  down : ω 1 < 0
  base : ∃ W, H = x K*W ∧ (border W).eval 0 ≠ 0
  value : (border T).eval 0 = c
  slope : (Polynomial.derivative (border T)).eval 0 ≠ 0

theorem Spot.bound (h : Spot ω H T c) (P : Plane K) : Bound ω P 0 := by
  intro m _
  rw [wt_pair]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) h.neg.le)
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) h.down.le)

theorem Spot.unit (h : Spot ω H T c) (hp : (border P).eval 0 ≠ 0) : Top ω P 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero,border_coeff] at hp
  exact top_of_mem (h.bound P) (mem_support_iff.mpr hp) (by simp [wt_idx])

theorem Spot.uniform (h : Spot ω H T c) : Top ω H (ω 0) := by
  obtain ⟨W,rfl,hw⟩ := h.base
  simpa only [add_zero] using
    (top_of_homogeneous (isWeightedHomogeneous_X K ω 0) (X_ne_zero _)).mul (h.unit hw)

theorem Spot.origin (h : Spot ω H T c) : border H = 0 := by
  obtain ⟨W,rfl,_⟩ := h.base
  simp

theorem Spot.order (h : Spot ω H T c) (hp : border P ≠ 0)
    (hb : Bound ω (subst H T P) A) :
    (((border P).rootMultiplicity c : ℤ)*ω 1) ≤ A := by
  have hh := order_comp hp h.slope
  rw [← border_at h.origin,h.value,row_order_zero] at hh
  have hn : border (subst H T P) ≠ 0 := by
    rw [border_at h.origin]
    intro hz
    have h₀ := ((Polynomial.comp_eq_zero_iff.mp hz).resolve_left hp).2
    apply h.slope
    rw [h₀,Polynomial.derivative_C,Polynomial.eval_zero]
  have hx := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hn
  rw [hh,border_coeff] at hx
  simpa only [wt_idx,Nat.cast_zero,zero_mul,zero_add] using hb _ (mem_support_iff.mpr hx)

theorem Spot.regular (h : Spot ω H T c) : Top ω (jac H T) 0 := by
  obtain ⟨W,rfl,hw⟩ := h.base
  apply h.unit
  rw [jac,pderiv_mul,pderiv_mul]
  simpa [border_dy] using mul_ne_zero hw h.slope

theorem Spot.pull (h : Spot ω H T c)
    (hp : Bound ω (subst H T P) A) :
    Bound ω (subst H T (pderiv 1 P)) (A-ω 1) := by
  have hu := h.uniform.bound.jac hp
  rw [jac_subst_right,mul_comm] at hu
  exact strip_factor h.regular hu (by omega)

theorem Spot.cross (h : Spot ω H T c)
    (hp : Bound ω (subst H T P) A) (hq : Bound ω (subst H T Q) B) :
    Bound ω (subst H T (jac P Q)) (A+B-ω 0-ω 1) := by
  have hu := hp.jac hq
  rw [jac_subst,mul_comm] at hu
  exact strip_factor h.regular hu (by omega)

theorem Spot.bracket (h : Spot ω H T c)
    (hp : Bound ω (subst H T P) A) (hq : Bound ω (subst H T Q) B) (E F : ℤ) :
    Bound ω (subst H T (localJac E F P Q)) (A+B-ω 1) := by
  rw [show localJac E F P Q = (E:Plane K)*(P*pderiv 1 Q) -
      (F:Plane K)*(Q*pderiv 1 P)-x K*jac P Q by unfold localJac radial jac; ring]
  simp only [map_sub,map_mul,map_intCast,subst_x]
  exact ((((h.bound _).mul (hp.mul (h.pull hq))).mono (by omega)).sub
    (((h.bound _).mul (hq.mul (h.pull hp))).mono (by omega))).sub
      ((h.uniform.bound.mul (h.cross hp hq)).mono (by omega))

end J2.ThreeEightyFour.Atlas
