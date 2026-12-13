module

public import J2.Light.Inverse
public import J2.Approx.PowerRow
public import J2.Residue.Regular

/-! # Local coordinates testing a prescribed light center -/

@[expose] public section
noncomputable section
namespace J2.Light
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q I T : Plane K} {f : Polynomial K} {n i q a m : ℕ}

structure Probe (K : Type*) [Field K] where
  I : Plane K
  T : Plane K
  unit : (border I).eval 0 ≠ 0
  simple : (Polynomial.derivative (border T)).eval 0 ≠ 0

namespace Probe
variable (v : Probe K)

def z := (border v.T).eval 0
def app := subst (x K*v.I) v.T

theorem border_app (P : Plane K) :
    border (v.app P) = (border P).comp (border v.T) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [app]
  | add p q hp hq => simp [hp,hq,Polynomial.add_comp]
  | mul_X p j ih =>
    rw [map_mul,map_mul,map_mul,ih,Polynomial.mul_comp]
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl|rfl <;> simp [app,x,border]

def moved (G : Polynomial K) : Probe K where
  I := v.I
  T := v.app (y K + along G)
  unit := v.unit
  simple := by rw [v.border_app,map_add,border_y,border_along,Polynomial.add_comp,Polynomial.X_comp,
      Polynomial.C_comp,map_add,Polynomial.derivative_C,add_zero]; exact v.simple

theorem moved_z (G : Polynomial K) : (v.moved G).z = v.z+G.eval 0 := by
  simp [moved,z,border_app,border_along]

theorem moved_app (G : Polynomial K) (P : Plane K) :
    (v.moved G).app (subst (x K) (moveY G) P) = v.app P := by
  have eq : subst (x K) (y K+along G) (subst (x K) (moveY G) P) = P := by
    simp [subst_subst,moveY,subst_along]
  rw [← congrArg v.app eq]
  unfold app moved
  simp only [app,subst_subst,subst_x]

open Polynomial in
theorem unit_order (hf : f ≠ 0) (q : ℕ) :
    let g := (border v.I)^q * f.comp (border v.T)
    g ≠ 0 ∧ g.natTrailingDegree = f.rootMultiplicity v.z := by
  have hu : (border v.I)^q ≠ 0 := pow_ne_zero _ (fun ht => v.unit (by rw [ht,Polynomial.eval_zero]))
  have hr := order_comp hf v.simple
  have hn : f.comp (border v.T) ≠ 0 := by
    intro he
    have hz : f.IsRoot v.z := by rw [IsRoot,z,← eval_comp,he,Polynomial.eval_zero]
    have hh := (rootMultiplicity_pos hf).mpr hz
    rw [he,rootMultiplicity_zero] at hr
    exact hh.ne hr
  refine ⟨mul_ne_zero hu hn,?_⟩
  rw [← row_order_zero,rootMultiplicity_mul (mul_ne_zero hu hn),
    rootMultiplicity_eq_zero (by rw [IsRoot,Polynomial.eval_pow]; exact pow_ne_zero _ v.unit),
    zero_add,hr]
  rfl

theorem starts (h : border P ≠ 0) (hz : (border P).rootMultiplicity v.z = n) :
    Starts (v.app P) n := by
  have ht := v.unit_order h 0
  simp only [pow_zero,one_mul,← v.border_app,hz] at ht
  exact ⟨ht.1,ht.2⟩

theorem pad (T : Plane K) (i : ℕ) :
    v.app (x K^i*T) = x K^i*(v.I^i*v.app T) := by simp [app,mul_pow,mul_assoc]

theorem order (h : Deep a n (v.app P)) (hp : P = x K^q*T) (ht : border T ≠ 0) :
    n ≤ q+a*(border T).rootMultiplicity v.z := by
  rw [hp,v.pad] at h
  have hu := v.unit_order ht q
  have hm : border (v.I^q*v.app T) = (border v.I)^q*(border T).comp (border v.T) := by
    rw [map_mul,map_pow,border_app]
  have he := ((entry_row (v.I^q*v.app T) q _).trans_ne
    (Polynomial.coeff_natTrailingDegree_ne_zero.mpr (hm.trans_ne hu.1)))
  have hh := h _ (mem_support_iff.mpr he)
  rw [wt_inward,idx_left,idx_right,one_mul,← Nat.cast_mul,hm,hu.2] at hh
  omega

theorem power (h : PowerRow n P q f) :
    ∃ g, PowerRow n (v.app P) q g ∧ g.natTrailingDegree = f.rootMultiplicity v.z := by
  obtain ⟨S,T,hh,ht⟩ := h.repr
  have hu := v.unit_order h.nz q
  exact ⟨_,⟨h.pos,hu.1,v.app S,v.I^q*v.app T,
    by rw [← map_pow,← map_sub,hh,v.pad],by rw [map_mul,map_pow,v.border_app,ht]⟩,hu.2⟩

theorem power_order [CharZero K] [IsAlgClosed K]
    (h : Deep a (a*n) (v.app P)) (hp : Starts (v.app P) n)
    (hn : 1 < n) (he : PowerRow n P q f) (hq : q ≤ a) :
    n-1 ≤ f.rootMultiplicity v.z := by
  obtain ⟨g,hg,hh⟩ := v.power he
  have hu : Bound (inward q 1) (v.app P) (-((q:ℤ)*↑(n*1:ℕ))) :=
    weaken (a := a) (b := 1) (v := 1) (by simpa [Deep] using h) (by decide) (by simpa)
  have ht := hg.weight hn (by decide : 0 < 1) (by simpa using hp) hu (by simp)
  simp only [mul_one,one_mul,hh] at ht
  apply Nat.le_of_mul_le_mul_left _ he.pos
  rw [Nat.mul_sub,mul_one]
  omega

end Probe
end J2.Light
