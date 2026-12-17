module

public import J2.DoubleNine.Model
public import J2.DoubleNine.Contact
public import J2.DoubleNine.Zero
public import J2.Poles.Three
public import J2.Approx.Lift

/-! # A global cubic approximation through the fourth correction -/

@[expose] public section
noncomputable section
namespace J2.DoubleNine
open Polynomial Residue Poles OneNinetySix

variable {K : Type*} [Field K] {P Q : Plane K} {L g : K[X]} {c d z u v : K} {k : ℕ}

theorem cubic (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v)
    (hl : L = (X-C u)*(X-C v)) :
    (X*L).Monic ∧ (X*L).natDegree = 3 ∧
    (X*L).rootMultiplicity 0 = 1 ∧ (X*L).rootMultiplicity u = 1 ∧
    (X*L).rootMultiplicity v = 1 := by
  have hm := (monic_X_sub_C u).mul (monic_X_sub_C v)
  subst L
  refine ⟨monic_X.mul hm,?_,simple_order (by simp) ?_,simple_order (by simp) ?_,
    simple_order (by simp) ?_⟩
  · rw [monic_X.natDegree_mul hm,(monic_X_sub_C u).natDegree_mul (monic_X_sub_C v)]
    simp
  · simp [derivative_mul,hu,hv]
  · simp [derivative_mul,hu,sub_ne_zero.mpr huv]
  · simp [derivative_mul,hv,sub_ne_zero.mpr huv.symm]

namespace Model
variable (h : Model P Q L c d)
include h

theorem starts (hn : X*L ≠ 0) (hz : (X*L).rootMultiplicity z = 1) :
    Starts (center z P) 3 ∧ Starts (center z Q) 4 := by
  constructor
  · apply row_center_starts (by rw [h.top]; exact pow_ne_zero _ hn)
    rw [h.top,order_pow hn,hz,mul_one]
  · apply row_center_starts (by rw [h.next]; exact pow_ne_zero _ hn)
    rw [h.next,order_pow hn,hz,mul_one]

theorem nonzero (hz : z ≠ 0) : UnitSource (center z P) (center z Q) := by
  obtain ⟨W,j,hj,he,hw⟩ := h.source
  refine ⟨center z W,?_,?_⟩
  · rw [center,localJac_subst_y,he,map_mul,map_pow,subst_x]
    simp [y]
  · rw [border_center,hw,coeff_zero_eq_eval_zero,eval_comp]
    simp [hz,hj]

variable [CharZero K]

theorem deep (hp : Starts P 3) (hq : Starts Q 4) :
    Bound (inward 5 2) (subst (x K) (undo c d) P) (-15) := by
  obtain ⟨W,_,_,he,_⟩ := h.source
  refine deepen h.left.reg h.right.reg (hp.shift (by simp [undo])) (hq.shift (by simp [undo]))
    ⟨subst (x K) (undo c d) W,?_⟩
  rw [localJac_subst_y,he,map_mul,map_pow,subst_x,
    show MvPolynomial.pderiv 1 (undo c d) = 1 by simp [undo,x,y],mul_one]

variable [IsAlgClosed K]

theorem zero_order (hn : X*L ≠ 0) (hz : (X*L).rootMultiplicity 0 = 1)
    (hk : k < 5) (he : PowerRow 3 P k g) :
    2 ≤ g.rootMultiplicity 0 := by
  obtain ⟨hp,hq⟩ := h.starts hn hz
  simp [center] at hp hq
  have hs : Starts (subst (x K) (undo c d) P) (3*1) := hp.shift (by simp [undo])
  have ht := (he.shift (by decide : 0 < 3) (-c)).shift (by decide : 0 < 2) (-d)
  rw [subst_subst,subst_x,show subst (x K) (shiftY 2 (-d)) (shiftY 3 (-c)) = undo c d by
    simp [shiftY,undo]; ring] at ht
  have hh := ht.initial_order (by decide) (by decide) hs (a := 5) (b := 2)
    (h.deep hp hq) (by decide)
  rw [row_order_zero]
  omega

theorem lift :
    ∃ T, border T = X*L ∧ Level (dir 1 1) T 3 ∧ x K^5 ∣ P-T^3 := by
  obtain ⟨u,v,hu,hv,huv,hl⟩ := h.marks
  obtain ⟨hm,hd,hz,ha,hb⟩ := cubic hu hv huv hl
  apply Approx.lift (by decide) hm.ne_zero hd h.top (Cover.diag h.left.degree)
  intro k g hk he _
  have hw (z : K) (h₀ : z ≠ 0) (hs : (X*L).rootMultiplicity z = 1) :
      2 ≤ g.rootMultiplicity z := by
    obtain ⟨hp,hq⟩ := h.starts hm.ne_zero hs
    rw [rootMultiplicity_eq_natTrailingDegree]
    exact contact hp hq (h.nonzero h₀) (he.at_center z) hk
  rw [hl,← mul_assoc,mul_pow,mul_pow]
  exact three_dvd he.nz hu hv huv (h.zero_order hm.ne_zero hz hk he)
    (hw u hu ha) (hw v hv hb)

end Model

end J2.DoubleNine
