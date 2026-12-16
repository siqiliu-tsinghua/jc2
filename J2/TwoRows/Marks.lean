module

public import J2.Minors.Tilt
public import J2.Minors.Allocation
public import J2.Moment.Three
public import J2.Residue.Mirror

/-! # A nonzero coefficient of the second Hankel determinant survives polynomial shifts -/

@[expose] public section
noncomputable section
namespace J2.TwoRows
open Polynomial Residue Moment Minors

variable {K : Type*} [Field K] {P Q R S D : Plane K} {T : ℕ → Plane K}
    {f g u L : K[X]} {i j m n d k γ : ℕ} {a : K}

theorem mark (t : Residue.Table P Q R m n γ) : Mark P Q m (slice R (m-1)) := by
  obtain ⟨L,_,hL⟩ := t.div
  refine ⟨t.monic.bound,L,?_,?_⟩
  · rw [hL,add_sub_cancel_left]
    exact t.low
  rw [hL,add_sub_cancel_left,t.monic.top,one_mul]

theorem piece (h : Mark P Q m f) (hm : MonicY P m) (N : ℕ) :
    ∃ W, Piece P Q P W m N ∧ slice W (m-1) = f := by
  obtain ⟨L,hl,he⟩ := h.data
  rw [hm.top,one_mul] at he
  exact ⟨_,whole hm hl ⟨L,by ring⟩ N,he⟩

theorem unique (h : Mark P Q m f) (t : Mark P Q m g) (hm : MonicY P m) : f = g := by
  ext i
  obtain ⟨W,hw,he⟩ := piece h hm (i+1)
  obtain ⟨V,hv,hf⟩ := piece t hm (i+1)
  have := x_dvd_entry (hw.unique hv rfl) (Nat.lt_succ_self i) (m-1)
  rw [← he,← hf,slice_coeff,slice_coeff]
  exact sub_eq_zero.mp (by simpa only [entry,MvPolynomial.coeff_sub] using this)

def Hit (P Q : Plane K) (m i : ℕ) : Prop :=
  ∃ f g u : K[X], Mark P Q m f ∧ Mark P (y K*Q) m g ∧ Mark P (y K*(y K*Q)) m u ∧
    (f*u-g*g).coeff i ≠ 0

theorem Hit.move (h : Hit P Q m i) (hm : 0 < m) (L : K[X]) :
    Hit (Moment.move L P) (Moment.move L Q) m i := by
  obtain ⟨f,g,u,ha,hb,hc,he⟩ := h
  refine ⟨_,_,_,ha.shift hm L,ha.next hb hm L,ha.third hb hc hm L,?_⟩
  rwa [show f*(u+L*g+L*(g+L*f))-(g+L*f)*(g+L*f) = f*u-g*g by ring]

theorem Hit.shear (h : Hit P Q m i) (hm : 0 < m) (k : ℕ) (a : K) :
    Hit (subst (x K) (shiftY k a) P) (subst (x K) (shiftY k a) Q) m i := by
  have ht : shiftY k a = moveY (-(C a*X^k)) := by simp [shiftY,moveY]
  rw [ht]
  exact h.move hm _

theorem Hit.read (h : Hit P Q m i)
    (t : ∀ j, Residue.Table P (y K^j*Q) (T j) m (j+n) γ) :
    (block (forward T m) (Fin.val : Fin 2 → ℕ) Fin.val).det.coeff i ≠ 0 := by
  obtain ⟨f,g,u,ha,hb,hc,he⟩ := h
  have hu : forward T m 0 = f := unique (by simpa [forward] using mark (t 0)) ha (t 0).monic
  have hv : forward T m 1 = g := unique (by simpa [forward] using mark (t 1)) hb (t 1).monic
  have hw : forward T m 2 = u := unique (by simpa [forward,sq,mul_assoc] using mark (t 2))
    hc (t 2).monic
  rw [Matrix.det_fin_two]
  change ((forward T m 0)*(forward T m 2)-(forward T m 1)*(forward T m 1)).coeff i ≠ 0
  rwa [hu,hv,hw]

end J2.TwoRows
