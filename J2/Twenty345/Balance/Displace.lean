module

public import J2.Twenty345.Balance.Nodes

/-! # The first affine numerator selects the center of the quintic -/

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

namespace Panel
variable (h : Panel g o t b p q l)
include h

theorem difference (hr : Record P Q f J α) (hu : q = u*p)
    {z : K} (hz : z ∈ group f 3) :
    (z-(o.s+u))*(border (quart o t b)).eval z = p := by
  have he : (nodes (group f 3)).eval z = 0 := by rw [nodes_split hz];simp
  rw [h.polynomial hr hu,quint,map_sub,map_mul,map_sub,borderZ,border_C,border_C,
    eval_sub,eval_mul,eval_sub,eval_sub,eval_C,eval_C,eval_C,eval_X] at he
  rw [← sub_sub]
  exact sub_eq_zero.mp he

theorem factor_A (hr : Record P Q f J α) (hu : q = u*p)
    (hd : A.natDegree = 1)
    (ha : ∀ z ∈ group f 3, A.eval z = first f α z*(derivative (nodes (group f 3))).eval z) :
    ∃ k : K, A = C k*(X-C (o.s+u)) := by
  have hp := h.pn hr
  have hs := g.toInput.profile.1
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (group f 3).card by omega)
  obtain ⟨c,_,he⟩ := four_interpolate hs (g.weights h.against4 hr)
    ⟨z,hz,mul_ne_zero (right_ne_zero_of_mul ((h.difference hr hu hz).trans_ne hp))
      (hr.points z hz).first_ne⟩
  refine ⟨c/p,nodes_ext (s := group f 3) (by omega) ?_ ?_⟩
  · exact (natDegree_C_mul_le _ _).trans_lt (by rw [hs,natDegree_X_sub_C];omega)
  intro i hi
  rw [eval_mul,eval_C,eval_sub,eval_X,eval_C,div_mul_eq_mul_div,eq_div_iff hp,
    ha i hi,← he i hi,← h.difference hr hu hi]
  ring

end Panel

end J2.Twenty345.Reverse
