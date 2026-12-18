module

public import J2.Twenty345.Balance.Replace

/-! # Matching the two scaled samples of the second local weights -/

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

omit [CharZero K] [IsAlgClosed K] in
theorem straight (s : Finset K) : vertical (nodes s) = lines (fun _ => 0) s := by
  simp [nodes,map_prod,lines,Cubic.line]

namespace Window
variable (g : Window P Q R f J 3)

theorem zero_square (hr : Record P Q f J α) :
    (g.mean (vertical (nodes (group f 3))^2)).coeff 2 = 0 := by
  apply (mul_eq_zero.mp _).resolve_left g.unit.1
  rw [← g.coefficient,straight]
  exact g.toInput.line_zero hr.points (j := 2) (W := 1) (by rw [mul_one])
    (by decide) (g.read _ _) (by decide)

theorem curved_moment (hr : Record P Q f J α) (j : ℕ) :
    Twenty345.moment (group f 3) (curved f α) j =
      g.scale*(g.mean (y K^j*vertical (nodes (group f 3))^2)).coeff 3 := by
  rw [← g.coefficient,straight]
  exact (g.toInput.next_row hr.points (j := j) (mul_comm ..) (g.read _ _)).symm

end Window

namespace Panel
variable (h : Panel g o t b p q l)
include h

theorem same_square (hr : Record P Q f J α) (hu : q = u*p) (hi : i < 4) :
    (g.mean (vertical (nodes (group f 3))^2)).coeff i =
      (g.mean (quint o t b p u^2)).coeff i := by
  obtain ⟨S,hl,he⟩ := h.pad hr hu
  have hb : Bound (axis 1) (1 : Plane K) 1 := by
    simpa using (bound_C (axis 1) (1:K)).mono (by decide : (0:ℤ) ≤ 1)
  simpa using (h.against5 hu).replace hl he hb hi

theorem pure (hr : Record P Q f J α) (hu : q = u*p) : o.e = 0 ∧ o.g = 0 := by
  have hh := g.zero_square hr
  rw [h.same_square hr hu (by decide),h.density,coeff_add,coeff_C,ite_eq_right (by decide),
    zero_add,coeff_mul_C] at hh
  have he := (mul_eq_zero.mp hh).resolve_right (h.pn hr)
  have hz := h.toFrame.Dquiet
  simp only [Bud.poly,coeff_add,coeff_C,coeff_C_mul_X_pow,coeff_C_mul_X] at he hz
  have hd := h.pair.nz
  norm_num [hd] at he
  norm_num [hd,he] at hz
  exact ⟨he,hz⟩

theorem sample (hr : Record P Q f J α) (hu : q = u*p) :
    Twenty345.moment (group f 3) (curved f α) 0 = p*o.d^2*g.scale := by
  rw [g.curved_moment hr,pow_zero,one_mul,h.same_square hr hu (by decide),h.cubic]
  ring

theorem sample_one (hr : Record P Q f J α) (hu : q = u*p) :
    Twenty345.moment (group f 3) (curved f α) 1 =
      (o.s-u)*Twenty345.moment (group f 3) (curved f α) 0 := by
  obtain ⟨S,hl,he⟩ := h.pad hr hu
  have hz := (h.against5 hu).replace hl he (boundZ o) (by decide : 3 < 4)
  rw [h.cubic_Z hu] at hz
  have hy : y K = o.Z + mc o.s := by simp [Bud.Z,h.toFrame.static]
  rw [g.curved_moment hr,pow_one,hy,add_mul,map_add,g.mean_const,coeff_add,hz,coeff_C_mul,
    h.same_square hr hu (by decide),h.cubic,h.sample hr hu,hu]
  ring

end Panel

end J2.Twenty345.Reverse
