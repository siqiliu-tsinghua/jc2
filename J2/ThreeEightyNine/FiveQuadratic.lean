module

public import J2.ThreeEightyNine.FiveDenominator

/-! # The discrepancy between the first two numerators is quadratic -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel Moment

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {H L F : K[X]} {l d e : ℕ} {M W : K[X]} {r : K} {D : K[X]}

namespace Five

theorem quadratic (g : Five P Q R T f J A) (h : Mother f F L W r)
    (ht : Tests T A (F*M) z) (hm : M.Monic) (hd : M.natDegree = 2) :
    (C (entry (T 2) 3 65)*numer T F 2 - numer T F 1^2).natDegree ≤ 2 := by
  let H := F*M
  let m := entry (T 2) 3 65
  let v := numer T F 1
  let w := numer T F 2
  have hH : H.natDegree = 5 := by
    unfold H
    rw [natDegree_mul h.cubic.ne_zero hm.ne_zero,h.three,hd]
  have hs := numerator_degree _ (F^7) (d:=12) (by rw [natDegree_pow,h.three]) (double_zero ht)
  change (transform (F^7) (twist (row T 5) (H^2) - (2*A) • twist (row T 4) H +
    A^2 • row T 3)).natDegree ≤ 12 at hs
  have he : ∀ G, row T 5 (F^7*G) = 0 := g.toThree.full_denominator h (r:=2) (by decide)
  rw [map_add,map_sub,map_smul,map_smul,transform_twist he (numerator_zero (g.gap 2)
    (by rw [natDegree_pow,hH]; decide)),g.first_row h (H:=H) (by omega) 3,g.common h 6,
    smul_eq_C_mul,smul_eq_C_mul] at hs
  let U := H^2*w-C (2*A)*(H*(F^3*v))+C (A^2)*(F^6*C m)
  let E := M*v-C (A*m)*F^2
  have hU : U.natDegree ≤ 12 := hs
  have hE : E.natDegree ≤ 3 := g.remainder h ht hd
  have eq : H^2*(C m*w-v^2) = C m*U-F^2*E^2 := by
    unfold U H E
    simp only [map_mul,map_pow,map_ofNat]
    ring
  apply cancel_degree (pow_ne_zero 2 (h.cubic.mul hm).ne_zero)
  change (H^2*(C m*w-v^2)).natDegree ≤ (H^2).natDegree + 2
  rw [eq,natDegree_pow,hH]
  apply (natDegree_sub_le _ _).trans
  exact max_le ((natDegree_C_mul_le _ _).trans hU)
    (natDegree_mul_le.trans (by rw [natDegree_pow,natDegree_pow,h.three]; omega))

theorem relations (g : Five P Q R T f J A) (h : Mother f F L W r) :
    let m := entry (T 2) 3 65
    let v := numer T F 1
    let w := numer T F 2
    (C m*w - v^2).natDegree ≤ 2 ∧
      ∃ (D : K[X]) (z : K), D.Monic ∧ D.natDegree = 3 ∧
        (D*v-C (A*m)*(X-C z)*F^2).natDegree ≤ 1 := by
  obtain ⟨M,z,hm,hd,ht⟩ := g.tests h
  obtain ⟨D,hD,hD',hh⟩ := g.cubic_test ht h hm hd
  exact ⟨g.quadratic h ht hm hd,D,z,hD,hD',g.linear h hD' hh⟩

end Five

end J2.ThreeEightyNine.Eights
