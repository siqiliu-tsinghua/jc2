module

public import J2.ThreeEightyNine.FiveOrbit
import J2.Residue.SwitchedDelay

/-! # Separating a single pole in the orbit of length five -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ}

def selector (z : K) : Plane K :=
  y K^4 + MvPolynomial.C z*y K^3 + MvPolynomial.C (z^2)*y K^2 +
  MvPolynomial.C (z^3)*y K^1 + MvPolynomial.C (z^4)*y K^0

omit [CharZero K] [IsAlgClosed K] in
theorem selector_zero (h : u^5 = z^5) (hn : u ≠ z) : (border (selector z)).eval u = 0 := by
  apply (mul_eq_zero.mp (show (u-z)*(border (selector z)).eval u = 0 by
    simp [selector,-mul_eq_zero]
    linear_combination h)).resolve_left (sub_ne_zero.mpr hn)

namespace Five

omit [CharZero K] [IsAlgClosed K] in
theorem select (g : Five P Q R T f J A) (z : K) :
    Tested P Q 5 (selector z) 1902 (z^2 * entry (T 2) 3 65) := by
  have a (j : ℕ) (h : ¬1902+(5*4-1)*j ≡ (5*4-1)*65 [MOD 5]) :=
    g.toThree.off_ray h
  have b := g.toThree.ray (j:=2) (i:=3) (l:=1902) (by decide) (by decide)
  have c := ((((a 4 (by decide)).add ((a 3 (by decide)).scale z)).add
    (b.scale (z^2))).add ((a 1 (by decide)).scale (z^3))).add ((a 0 (by decide)).scale (z^4))
  simpa only [selector,mul_zero,zero_add,add_zero] using c

theorem initial (g : Five P Q R T f J A) (hz : z^5 = A) :
    ∃ v ≠ (0:K), Value (center z (left5 P)) (center z (selector z * right5 Q)) 12 3000 1902 v := by
  have hn : z ≠ 0 := fun h => g.ne (by rw [← hz,h]; norm_num)
  have hs : Sample (left5 P) (selector z * right5 Q) 66 3000 1902
      (z^2 * entry (T 2) 3 65) := g.select z
  obtain ⟨u,k,v,hk,he,hv,hv'⟩ := hs.pole (by decide) (by decide)
    (mul_ne_zero (pow_ne_zero _ hn) g.toThree.seed)
  rw [map_mul] at hv
  have hc : (-9:ℤ)*k ≤ 36 := by omega
  have hj := g.source.centered u
  obtain ⟨B,D,hw,hb,rfl⟩ := hv
  have ht := hw.power_weight hk hb (by decide : 1902+2*36 < 3000) hv' (hj.multiple _) hc
  have hu : u ≠ 0 := by rintro rfl; rw [g.six] at he; omega
  obtain ⟨hu',h12⟩ := g.outer u hu (he.symm ▸ hk)
  obtain rfl : k = 12 := he.symm.trans h12
  have hh : u = z := by
    by_contra hne
    have h1 := hw.power_sharp hk hb (by decide) hv' (hj.multiple _) hc (by decide) (by decide)
    have hg : (border (center u (selector z))).eval 0 = 0 := by
      rw [border_center,eval_comp,eval_add,eval_X,eval_C,zero_add]
      exact selector_zero (hu'.trans hz.symm) hne
    have hf := hw.factor_weight hk hb (by decide) hv' hj hc (by decide : 0 < 1)
      (by decide : 0 < 1) (by decide) (by simpa using h1)
      (zoom_at_zero hg (le_refl 1) (le_refl 1))
    omega
  subst u
  refine ⟨_,hv',B,D,?_,hb,rfl⟩
  rwa [map_mul]

end Five

end J2.ThreeEightyNine.Eights
