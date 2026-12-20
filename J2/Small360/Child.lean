module

public import J2.Small360.Depressed
public import J2.Poles.FiveClock
public import J2.Poles.DoubleMoments
public import J2.Residue.Drift
public import J2.MomentOrder.Group

/-! # The fivefold face in its unscaled coordinates -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q U V G W R : Plane K}
  {z J u t c w d q : K} {f g L p : K[X]} {v i j a b m n k l : ℕ}

structure Child (P Q : Plane K) (f : K[X]) (u J : K) (v : ℕ) : Prop where
  index : v = 1 ∨ v = 2 ∨ v = 3
  unit : u ≠ 0
  monic : f.Monic
  degree : f.natDegree = 5
  top : ∀ z : K, f.rootMultiplicity z ≤ 3
  heavy : ∃ z : K, 2 ≤ f.rootMultiplicity z
  first : border P = (C u*f)^2
  second : border Q = (C u*f)^3
  jn : J ≠ 0
  eqn : localJac (↑(2*(5*v):ℕ)) (↑(3*(5*v):ℕ)) P Q =
    MvPolynomial.C J*x K^((2+3)*(5*v)-4*v)

namespace Child
variable (h : Child P Q f u J v)
include h

theorem source : Source P Q (2*(5*v)) (3*(5*v)) (4*v) := by
  refine ⟨J,?_⟩
  rw [h.eqn]
  congr 2
  omega

theorem centered (z : K) :
    localJac (↑(2*(5*v):ℕ)) (↑(3*(5*v):ℕ)) (center z P) (center z Q) =
      MvPolynomial.C J*x K^((2+3)*(5*v)-4*v) := by
  rw [center,localJac_subst_y,h.eqn]
  simp [y]

theorem chart (hz : f.rootMultiplicity z = k) (hk : 2 ≤ k) :
    Chart (center z P) (center z Q) 2 3 (5*v) (4*v) k := by
  have hv := h.index
  have hn := mul_ne_zero (C_ne_zero.mpr h.unit) h.monic.ne_zero
  have ht : ((C u*f).comp (X+C z)).rootMultiplicity 0 = k := by
    rw [rootMultiplicity_eq_natTrailingDegree,map_zero,add_zero,comp_X,
      ← rootMultiplicity_eq_natTrailingDegree,rootMultiplicity_mul hn,rootMultiplicity_C,zero_add,hz]
  have hn' := mt (comp_X_add_C_eq_zero_iff (t := z)).mp hn
  refine ⟨by decide,by decide,by decide,by omega,by rcases hv with rfl|rfl|rfl <;> omega,
    by omega,?_,?_,J,h.jn,h.centered z⟩
  · exact Double.Column.starts (by rw [border_center,h.first,pow_comp]) hn' ht
  · exact Double.Column.starts (by rw [border_center,h.second,pow_comp]) hn' ht

theorem factor (hz : f.rootMultiplicity z = k) :
    ∃ g, C u*f = (X-C z)^k*g ∧ g.eval z ≠ 0 ∧ g.eval z = u*amplitude f k z := by
  obtain ⟨T,hT,ht⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hT
  refine ⟨C u*T,by rw [hT,mul_left_comm],?_,by rw [eval_mul,eval_C,amplitude_factor hT]⟩
  rw [eval_mul,eval_C]
  exact mul_ne_zero h.unit ht

variable [CharZero K] [IsAlgClosed K]

theorem light (hi : i < 10*v)
    (hw : Value (center z P) (center z (G*Q)) 2 128 i w) : w = 0 := by
  have := h.index
  rw [map_mul] at hw
  exact MomentOrder.light (h.source.centered z).single (l := 2) (by omega)
    (by omega) (by omega) (by decide) le_rfl hw

theorem double_early (hz : f.rootMultiplicity z = 2) (hi : i < 7*v)
    (hw : Value (center z P) (center z (G*Q)) 4 128 i w) : w = 0 := by
  have hh := h.chart hz le_rfl
  have ht := terminal h.index (Or.inl rfl)
  rcases h.index with rfl|rfl|rfl
  · exact weight_early hh ht (a := 7) (b := 3)
      (by decide) rfl (by omega) (by decide) hw
  · exact weight_early hh ht (a := 14) (b := 3)
      (by decide) rfl (by omega) (by decide) hw
  exact weight_early hh ht (a := 7) (b := 1)
    (by decide) rfl (by omega) (by decide) hw

theorem triple_early (hz : f.rootMultiplicity z = 3) (hi : i < 6*v)
    (hw : Value (center z P) (center z (G*Q)) 6 128 i w) : w = 0 := by
  have hh := h.chart hz (by decide)
  have ht := terminal h.index (Or.inr rfl)
  rcases h.index with rfl|rfl|rfl
  · exact weight_early hh ht (a := 3) (b := 2)
      (by decide) rfl (by omega) (by decide) hw
  · exact weight_early hh ht (a := 3) (b := 1)
      (by decide) rfl (by omega) (by decide) hw
  exact weight_early hh ht (a := 9) (b := 2)
    (by decide) rfl (by omega) (by decide) hw

end Child

end J2.Small360
