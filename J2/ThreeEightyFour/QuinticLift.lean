module

public import J2.ThreeEightyFour.QuinticStart
import J2.Approx.WeightedLift
import J2.FiveOrbit.Weight
import J2.Light.Pair

/-! # Polynomial fifth roots to the precision of the three simple roots -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V S T : Plane K} {z w a c J : K} {f G : K[X]} {i j n b m q : ℕ}

variable {d : ℕ}

namespace Parent

omit [CharZero K] [IsAlgClosed K] in
theorem start (h : Parent P Q f J) : Starts P 25 :=
  Double.Column.starts h.first h.monic.ne_zero h.origin

theorem simple (h : Parent P Q f J) (hz : z ≠ 0) (hof : f.rootMultiplicity z = 1)
    (hb : 0 < b) (hq : q < 8*(b+1)) (hr : PowerRow 5 (y K^(5*d)*P^b) q G) :
    4*b ≤ G.rootMultiplicity z := by
  have hs : Starts (center z P) 5 := by
    simpa [translateY,center] using (arc_starts h.first h.monic.ne_zero hof
      (show (C z).eval 0 = z by simp))
  obtain ⟨p,he,hp,_⟩ := J2.Light.unit_arc (a := 8) (E := 40) (F := 48) (c := 7)
    (W := MvPolynomial.C J) hs (by decide) rfl (by decide)
    (h.equation.trans (mul_comm _ _)) (by simpa using h.jn) (by decide +kernel)
  have hu : Starts (translateY p (y K^(5*d))) 0 := by
    have hh : (border (translateY p (y K^(5*d)))).eval 0 ≠ 0 := by
      simp [translateY,border_along,he,hz]
    exact ⟨fun he => hh (by rw [he,eval_zero]),xt_zero hh⟩
  have ha := hu.mul ((arc_starts h.first h.monic.ne_zero hof he).pow b)
  have ht := (Residue.nonpos (translateY p (y K^(5*d))) 8 1).mul
    ((show Bound (inward 8 1) (translateY p P) (-((8:ℤ)*↑(5*1:ℕ))) from hp).inward_power b)
  rw [zero_add,mul_left_comm b,mul_one] at ha
  have hc := hr.translate he
  rw [map_mul,map_pow _ P] at hc
  have ht' : Bound (inward 8 1) (translateY p (y K^(5*d)) * (translateY p P)^b)
      (-((8:ℤ)*↑(5*b:ℕ))) := ht.mono (by push_cast; omega)
  have hh := hc.initial_order (a := 8) (b := 1) (by decide) hb ha ht' (by decide)
  rw [rootMultiplicity_eq_natTrailingDegree]
  omega

theorem lift (h : Parent P Q f J) (hb : 0 < b)
    (hd : 2*(8*(b+1)-1) ≤ 3*(d+5*b)) (hu : 3*(d+5*b) ≤ 2*(8*(b+1))) :
    ∃ T : Plane K, border T = X^d*f^b ∧ Level (dir 1 1) T (d+8*b) ∧
      Bound (inward 3 2) T (-((3:ℤ)*↑(d+5*b:ℕ))) ∧
      x K^(8*(b+1)) ∣ y K^(5*d)*P^b-T^5 := by
  have he : 5*d+b*25 = 5*(d+5*b) := by omega
  have hs := h.start.ypow_mul (5*d) b
  have hw := (show Bound (inward 3 2) P (-((3:ℤ)*↑(25:ℕ))) from h.hp).ypow_mul (5*d) b
  rw [he] at hs hw
  have hf := mul_ne_zero (pow_ne_zero d (X_ne_zero (R := K))) (pow_ne_zero b h.monic.ne_zero)
  have dg : (X^d*f^b).natDegree = d+8*b := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ h.monic.ne_zero),
      natDegree_X_pow,natDegree_pow,h.degree,mul_comm b]
  have hh : border (y K^(5*d)*P^b) = (X^d*f^b)^5 := by
    rw [map_mul,map_pow,border_y,map_pow,h.first,mul_pow,← pow_mul,← pow_mul,← pow_mul,
      mul_comm d,mul_comm b]
  have hl : Level (dir 1 1) (y K^(5*d)*P^b) (5*(d+8*b)) :=
    (((bound_y K _).pow _).mul (h.lp.pow b)).mono (by simp; omega)
  have test {q : ℕ} {G : K[X]} (hq : q < 8*(b+1))
      (hr : PowerRow 5 (y K^(5*d)*P^b) q G) : (X^d*f^b)^(5-1) ∣ G := by
    apply GD.dvd_of_orders (pow_ne_zero _ hf)
    intro z
    rw [order_pow hf,rootMultiplicity_mul hf,order_pow h.monic.ne_zero]
    by_cases hz : z = 0
    · subst z
      rw [row_order_zero,natTrailingDegree_X_pow,h.origin,row_order_zero]
      have ho := hr.initial_order (a := 3) (b := 2) (by decide) (by omega) hs hw (by decide)
      omega
    rw [rootMultiplicity_eq_zero (by simp [IsRoot,hz]),zero_add]
    rcases (h.light z hz).eq_or_lt with ho|ho
    · rw [ho,mul_one]
      exact h.simple hz ho hb hq hr
    · rw [show f.rootMultiplicity z = 0 by omega]
      simp
  obtain ⟨T,ht,hl,W,htw⟩ := Approx.lift_bounded (by decide : 1 < 5) hf dg hh
    (by decide : (0:ℤ) ≤ 1) hl test
  have ht' := starts_pow hs htw (by omega) (by decide)
  exact ⟨T,ht,hl,ht'.power_bound hs (by omega) (by decide) hw ⟨W,htw⟩ hu (by omega),W,htw⟩

end Parent

end J2.ThreeEightyFour.Quintic
