module

public import J2.SixteenFive.Center
public import J2.Poles.IntegralSimple
public import J2.Residue.FirstIndex
public import J2.Residue.UnitLeading
public import J2.Cover.Recover

/-! # Square of the weighted leading term at a simple point of the elevenfold orbit -/

@[expose] public section
noncomputable section
namespace J2.SixteenFive
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q R H U V : Plane K}
    {u v a b z w t J δ : K} {f g A B T L : K[X]} {m n i j l k : ℕ}
open scoped Classical
variable [CharZero K] [IsAlgClosed K]

structure Model (P Q : Plane K) (f : K[X]) (J u : K) : Prop extends
    Face 2 3 8 28 16 P Q f J where
  unit : u ≠ 0
  column : f = X^5*(X^11+C u)
  zero : f.rootMultiplicity 0 = 5
  side : ∀ z, z ≠ 0 → 0 < f.rootMultiplicity z → f.rootMultiplicity z = 1
  leftChar : Cover.Character 6 11 5 P
  rightChar : Cover.Character 6 11 2 Q

namespace Model
variable (h : Model P Q f J u)
include h

omit [IsAlgClosed K] [CharZero K] in
theorem power (hz : z ≠ 0) (ho : f.IsRoot z) : z^11 = -u := by
  rw [IsRoot,h.column,eval_mul,eval_pow,eval_X,eval_add,eval_pow,eval_X,eval_C] at ho
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp ho).resolve_left (pow_ne_zero 5 hz))

theorem simple (hz : z ≠ 0) (ho : f.rootMultiplicity z = 1)
    (hv : Value (center z P) (center z (y K^j*Q)) 2 100 i v) :
    (i < 6 → v = 0) ∧ (i = 6 → j = 6 → 60*(11*v/u)^2 = -(J/11/u^5)) := by
  obtain ⟨g,hg,_⟩ := order_factor h.monic.ne_zero z
  rw [ho] at hg
  have hc := h.chart ho (by decide)
  obtain ⟨U,V,path,h',t⟩ := hc.forced (a := 3) (b := 1) (by decide +kernel) (by decide) rfl
  have hh := t.endForm h' path h.first h.second (h.centered z) hg (d := 5) rfl (by decide) rfl
  rw [map_mul] at hv
  obtain ⟨W,hw,hv₂⟩ := path.weighted hv (by decide)
  have hw' : Bound (inward (↑(3:ℕ)) (↑(1:ℕ))) W (-((↑(3:ℕ):ℤ)*↑(0:ℕ))) :=
    by simpa using nonpos W 3 1
  obtain ⟨hb,hd⟩ := hw'.initial_mul t.second
  rw [zero_add] at hb hd
  refine ⟨fun hi => hv₂.early (by decide) t.ap t.bp t.first hb (by omega) (by decide),?_⟩
  rintro rfl rfl
  obtain ⟨D,hD,hv',hd'⟩ := hv₂.leading (by decide) t.ap t.bp t.first hb rfl (by decide) hh.da
  have he : initialCol W 3 1 0 = C (z^6) := by
    have hx := initial_unit W (z := 0) (by decide : 0 < 3) (by decide : 0 < 1)
    rw [hw,border_center,eval_comp] at hx
    simpa [center] using hx
  rw [hd,he] at hd'
  have hn := pow_ne_zero 6 hz
  have ht : initialCol U 3 1 2 ∣ initialCol V 3 1 3-D*C (z^6)⁻¹ := by
    convert dvd_mul_of_dvd_left hd' (C (z^6)⁻¹) using 1
    rw [sub_mul,mul_comm (C _),mul_assoc,← map_mul,mul_inv_cancel₀ hn,map_one,mul_one]
  have he' := hh.simple_integral (v := v/z^6) (R := D*C (z^6)⁻¹)
    (by rw [degree_mul_C (inv_ne_zero hn)]; simpa using hD)
    (by rw [coeff_mul_C,hv']; ring) ht
  have heval : (derivative f).eval z = g.eval z := by rw [hg,pow_one]; simp [derivative_mul]
  have hp := h.power hz ((rootMultiplicity_pos h.monic.ne_zero).mp (by omega))
  have hdg : g.eval z = -11*z^4*u := by
    rw [← heval,h.column]
    norm_num [derivative_mul,derivative_pow,map_ofNat]
    linear_combination 16*z^4*hp
  rw [hdg] at he'
  norm_num at he'
  have := h.unit
  field_simp at he' ⊢
  linear_combination -he'

end Model

end J2.SixteenFive
