module

public import J2.Twenty345.Balance.Density

/-! # Replacing the moving quintic by its constant term in a square pairing -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Reverse
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Poles Minors Residue
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R B U V : Plane K} {J z w : K} {f A D : K[X]} {T : ℕ → Plane K}
    {i j n k d N : ℕ} {M : ℕ → K[X]} {I H : Fin 3 → ℕ} {c : ℤ}
variable {o : Bud K} {G H' S : Plane K} {v t : K}
open MvPolynomial renaming C → mc
variable {a b u p q r : K} {F W L : K[X]} {α : K → K}
variable {g : Window P Q R f J 3} {l : K}

theorem Window.Against.low (h : g.Against o G k) (hl : Low S k) :
    g.mean (S*G) = 0 := by
  rw [Trace.expand hl,Finset.sum_mul,map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have he := h.translated 0 i (by have := Finset.mem_range.mp hi;omega)
  rw [pow_zero,one_mul] at he
  rw [mul_assoc,g.mean_along,he,mul_zero]

theorem Window.Against.replace (h : g.Against o G 5) (hl : Low S 4)
    (he : H' = G+x K^2*S) (hv : Bound (axis 1) V 1) (hi : i < 4) :
    (g.mean (V*H'^2)).coeff i = (g.mean (V*G^2)).coeff i := by
  have hd : g.mean (V*S*G) = 0 := h.low ((hv.mul hl).mono (by decide))
  rw [he,show V*(G+x K^2*S)^2 = V*G^2+along (2*X^2)*(V*S*G)+along (X^4)*(V*S^2)
    by simp only [map_mul,map_ofNat,map_pow,along_X];ring,
    map_add,map_add,g.mean_along,g.mean_along,hd,mul_zero,add_zero,coeff_add,
    coeff_X_pow_mul',ite_eq_right (by omega),add_zero]

omit [CharZero K] [IsAlgClosed K] in
theorem boundZ (o : Bud K) : Bound (axis 1) o.Z 1 :=
  (bound_y K _).sub (((((bound_x K _).C_mul _).mono (by decide :
    axis 1 0 ≤ 1))).add ((bound_C _ _).mono (by decide)))

namespace Panel
variable (h : Panel g o t b p q l)
include h

theorem pad (hr : Record P Q f J α) (hu : q = u*p) :
    ∃ S, Low S 4 ∧ vertical (nodes (group f 3)) = quint o t b p u+x K^2*S := by
  have hd : X^2 ∣ o.poly t-C t := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_sub]
    interval_cases i
    · rw [coeff_zero_eq_eval_zero];simp [Bud.poly]
    rw [h.toFrame.Dquiet];simp
  obtain ⟨A,ha⟩ := hd
  let S := along A*((o.Z-mc u)*(o.Z^2-along (C t)+o.quad t))
  have hl := boundZ o
  have hz : Bound (axis 1) (o.Z-mc u) 1 := hl.sub ((bound_C _ _).mono (by decide))
  have hf (B : K[X]) : Bound (axis 1) (o.Z^2-along B) 2 :=
    (hl.pow 2).sub ((along_bound B).mono (by decide))
  refine ⟨S,((along_bound A).mul (hz.mul ((hf _).add (hf _)))).mono (by decide),?_⟩
  have he : vertical (border o.Z) = o.Z := by simp [Bud.Z,h.toFrame.static]
  have hw : o.poly t = X^2*A+C t := sub_eq_iff_eq_add.mp ha
  rw [h.polynomial hr hu]
  unfold S quint quart Bud.quad
  simp only [map_sub,map_mul,map_pow,border_C,vertical_C,he,border_along,hw,
    border_x,map_zero,map_add,along_C,along_X]
  ring

end Panel

end J2.Twenty345.Reverse
