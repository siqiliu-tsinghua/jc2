module

public import J2.Twenty345.Balance.Samples

/-! # Recovering the second affine numerator from the two samples -/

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
variable {s : Finset K} {m : K → ℕ} {c j₀ : K}

omit [IsAlgClosed K] in
theorem common_second (hr : Record P Q f J α)
    (hh : Link f s m j₀ c A W v)
    (ha : ∀ z ∈ group f 3, A.eval z = first f α z*(derivative (nodes (group f 3))).eval z)
    (hz : z ∈ group f 3) :
    (-3*J*(W.eval z*curved f α z))*gap (group f 3) id z = v*j₀ := by
  have hi : z ∈ fibre s m 3 := by rwa [hh.roots]
  have he := (hr.points z hz).ratio
  rw [nodes_amplitude hz (hh.split hh.shape)] at he
  have he' : gap (group f 3) id z = (derivative (nodes (group f 3))).eval z :=
    (sites_derivative id hz).symm
  apply mul_right_cancel₀ (hh.at_triple hi).2
  rw [he',curved,← hh.product hh.shape hz,mul_right_comm v,← hh.eqn z hi,ha z hz]
  linear_combination -((derivative (nodes (group f 3))).eval z)^3*W.eval z*
    (part s id m 0).eval z*he

omit [IsAlgClosed K] [CharZero K] in
theorem sum_affine {w : K → K} (hw : W.natDegree ≤ 1)
    (he : ∑ i ∈ s, W.eval i*w i = 0)
    (hn : moment s w 0 ≠ 0) (hv : moment s w 1 = z*moment s w 0) :
    ∃ k : K, W = C k*(X-C z) := by
  obtain ⟨k,d,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hw
  have hh : k*moment s w 1 + d*moment s w 0 = 0 := by
    simp only [moment,pow_zero,pow_one,one_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun i _ => by simp [add_mul,mul_assoc]).trans he
  have hd : k*z+d = 0 := by
    apply mul_right_cancel₀ hn
    rw [add_mul,mul_assoc,← hv,hh,zero_mul]
  exact ⟨k,by rw [eq_neg_of_add_eq_zero_right hd,map_neg,map_mul];ring⟩

namespace Panel
variable (h : Panel g o t b p q l)
include h

theorem factor_U (hr : Record P Q f J α) (hu : q = u*p)
    (hh : Link f s m j₀ c A W v)
    (ha : ∀ z ∈ group f 3, A.eval z = first f α z*(derivative (nodes (group f 3))).eval z) :
    ∃ k : K, W = C k*(X-C (o.s-u)) := by
  have he := sum_gap (s := group f 3) (x := id) (V := 1) (c := v*j₀)
    (v := fun i => -3*J*(W.eval i*curved f α i))
    (fun i hi => by rw [eval_one,mul_one];exact common_second hr hh ha hi)
    (Set.injOn_id _) (by rw [g.toInput.profile.1,natDegree_one];decide)
  rw [← Finset.mul_sum,g.toInput.profile.1,coeff_one,ite_eq_right (by decide),mul_zero] at he
  apply sum_affine hh.linearU ((mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (by norm_num) g.jn)) _ (h.sample_one hr hu)
  rw [h.sample hr hu]
  exact mul_ne_zero (mul_ne_zero (h.pn hr) (pow_ne_zero _ h.pair.nz)) g.unit.1

end Panel

end J2.Twenty345.Reverse
