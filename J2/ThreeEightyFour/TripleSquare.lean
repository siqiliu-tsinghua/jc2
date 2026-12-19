module

public import J2.ThreeEightyFour.TripleFlat
public import J2.Residue.NextAmplitude
import J2.Residue.CarryPowers
import J2.Approx.Window
import J2.Residue.FirstVariation
import J2.Twin.Delay

/-! # The first two test coefficients for a squared denominator -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.TripleColumn
open Polynomial Residue Poles

variable {K : Type*} [Field K]
    {P Q U V E F W : Plane K} {J z u v b w t : K} {g : K[X]} {d i : ℕ}

theorem linear_test (z α : K) (T : Plane K) :
    test 5 4 z α T (vertical (X-C z)) =
      x K^4*(MvPolynomial.C α+x K*y K+x K^4*T) := by
  rw [map_sub,vertical_X,vertical_C,test,map_sub,subst_y,subst_C]
  norm_num
  ring

theorem constant_test (z α : K) (T : Plane K) (g : K[X]) :
    coeffX (test 5 4 z α T (vertical g)) 1 = 0 := by
  obtain ⟨H,hH⟩ := dvd_iff_isRoot.mpr (show (g-C (g.eval z)).IsRoot z by simp [IsRoot])
  have hd : x K^4 ∣ test 5 4 z α T (vertical g)-MvPolynomial.C (g.eval z) := by
    have he := congrArg (fun p : K[X] => test 5 4 z α T (vertical p)) hH
    rw [map_sub,map_mul,vertical_C,map_sub,map_mul,linear_test,
      show test 5 4 z α T (MvPolynomial.C (g.eval z)) = MvPolynomial.C (g.eval z) from
        subst_C ..] at he
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  rw [coeffX_eq hd (by decide),show MvPolynomial.C (g.eval z) =
    x K^0*vertical (C (g.eval z)) by simp,coeffX_x_vertical,ite_eq_right (by decide)]

theorem derivative_test (α : K) (T : Plane K) (hg : g.eval z = 0) :
    ∃ W, test 5 4 z α T (vertical g) = x K^4*W ∧ coeffX W 1 = C ((derivative g).eval z)*X := by
  obtain ⟨H,hH⟩ := dvd_iff_isRoot.mpr (show g.IsRoot z from hg)
  let D := MvPolynomial.C α+x K*y K+x K^4*T
  have hd : coeffX D 1 = X := by
    rw [show D = x K^0*vertical (C α)+x K^1*vertical X+x K^4*T by simp [D],
      coeffX_add,coeffX_add,coeffX_x_vertical,coeffX_x_vertical,
      coeffX_vanish (dvd_mul_right (x K^4) T) (by decide)]
    simp
  refine ⟨D*test 5 4 z α T (vertical H),?_,?_⟩
  · rw [hH,map_mul,map_mul,linear_test,mul_assoc]
  rw [first_product,hd,constant_test,Twin.border_test (by decide) (by decide),border_vertical]
  rw [hH,derivative_mul,derivative_sub,derivative_C,derivative_X]
  simp only [zero_add,sub_zero,mul_one,eval_add,eval_mul,eval_sub,eval_X,
    eval_C,sub_self,zero_mul,add_zero,mul_comm]

open Cluster

theorem Face.degree (h : Face E F J u v b) : (border E).natDegree = 9 :=
  natDegree_eq_of_le_of_coeff_ne_zero h.left.1 (by rw [h.left.2]; exact pow_ne_zero _ h.unit)

theorem Face.squared (h : Face E F J u v b)
    (hf : coeffX E 1 = 0 ∧ coeffX F 1 = 0)
    (hi : AtIndex (E^2) (W*F^2) 18 2 1 w)
    (ha : Amplitude ((border E)^2) (coeffX W 1*(border F)^2) t) : w = t := by
  have hd : (border (E^2)).natDegree = 18 := by rw [map_pow,natDegree_pow,h.degree]
  have hm := hi.amplitude (by decide) (by decide) hd (Or.inl rfl) (by intro h12; contradiction)
  have he : coeffX (E^2) 1 = 0 := by rw [sq,first_product,hf.1];simp
  have hh : coeffX (F^2) 1 = 0 := by rw [sq,first_product,hf.2];simp
  rw [map_pow,he,first_product,hh,map_pow,mul_zero,zero_add,zero_mul,sub_zero] at hm
  exact hm.unique ha.extend

theorem Terminal.read (h : Terminal P Q U V z J u v b)
    (hw : Value (center z (P^2)) (center z (vertical g*Q^2)) 18 100 i w)
    (hl : d ≤ 4) (hi : 4*i+85 = 1+(120+d))
    (ht : ∀ (α : K) (T : Plane K), ∃ W, test 5 4 z α T (vertical g) = x K^d*W ∧
      Amplitude ((first u v b)^2) (coeffX W 1*(second u v b)^2) t) : w = t := by
  obtain ⟨α,T,hm⟩ := h.path.carry_powers
  obtain ⟨W,he,ha⟩ := ht α (zoom 5 4 T)
  have hp : Carry (center z (P^2)) (center z (Q^2)) (U^2) (V^2) α T := by
    rw [map_pow,map_pow]
    exact hm 2 2
  have ht : AtIndex (focus 5 4 (2*(3*3)) (U^2)) (W*focus 5 4 (2*(4*3)) (V^2)) 18 2 1 w :=
    hp.descend hw (by decide) h.tie.ap h.tie.bp (h.tie.first.inward_power 2)
      (h.tie.second.inward_power 2) he hi (by omega)
  rw [h.tie.first.focus_power,h.tie.second.focus_power] at ht
  exact h.form.squared h.flat ht (by rw [h.form.one,h.form.two];exact ha)

theorem Terminal.early (h : Terminal P Q U V z J u v b) (hi : i < 10)
    (hw : Value (center z (P^2)) (center z (vertical g*Q^2)) 18 100 i w) : w = 0 := by
  rcases (show i ≤ 9 by omega).eq_or_lt with rfl|hlt
  · apply h.read hw (d := 0) (by decide) rfl
    intro α T
    refine ⟨_,(one_mul _).symm.trans (by rw [pow_zero]),?_⟩
    rw [constant_test,zero_mul]
    have hd : ((first u v b)^2).natDegree = 18 := by
      rw [← h.form.one,natDegree_pow,h.form.degree]
    exact Amplitude.small (by rw [hd,natDegree_zero];decide)
  obtain ⟨α,T,hm⟩ := h.path.carry_powers
  have hp : Carry (center z (P^2)) (center z (Q^2)) (U^2) (V^2) α T := by
    rw [map_pow,map_pow]
    exact hm 2 2
  exact hp.early hw (by decide) h.tie.ap h.tie.bp (h.tie.first.inward_power 2)
    (h.tie.second.inward_power 2) (d := 0) (by simp) (by omega) (by decide)

theorem Terminal.tenth (h : Terminal P Q U V z J u v b)
    (hw : Value (center z (P^2)) (center z (vertical g*Q^2)) 18 100 10 w)
    (hg : g.eval z = 0) (ha : Amplitude ((first u v b)^2) (X*(second u v b)^2) t) :
    w = (derivative g).eval z*t := by
  apply h.read hw (d := 4) le_rfl rfl
  intro α T
  obtain ⟨W,he,hc⟩ := derivative_test α T hg
  exact ⟨W,he,by rw [hc,mul_assoc];exact ha.scale _⟩

end J2.ThreeEightyFour.TripleColumn
