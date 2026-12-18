module

public import J2.Twenty345.Balance.Cell

/-! # Five vanishing pairings force divisibility by the triple root polynomial -/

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

omit [IsAlgClosed K] [CharZero K] in
theorem five_null {s : Finset K} {w : K → K} (hs : s.card = 5)
    (hh : InitialMoments s w 5) (hz : z ∈ s) : w z = 0 := by
  by_contra hn
  have hn' : interp s w 0 ≠ 0 := by
    intro he
    have := interp_eval (w := w) hz
    rw [he,eval_zero] at this
    exact mul_ne_zero hn (nodes_simple hz) this.symm
  have hd : (interp s w 5).natDegree ≤ 4 := by
    refine natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
    apply (natDegree_C_mul_le _ _).trans
    rw [nodes_degree,Finset.card_erase_of_mem hi,hs]
  rw [← interp_shift hh,natDegree_mul (pow_ne_zero _ X_ne_zero) hn',natDegree_X_pow] at hd
  omega

namespace Window
variable (g : Window P Q R f J 3)

def Against (o : Bud K) (G : Plane K) (k : ℕ) : Prop :=
  ∀ j < k, g.mean (o.Z^j*G) = 0

theorem Against.translated {g : Window P Q R f J 3} (h : g.Against o G k)
    (j i : ℕ) (hi : j+i < k) : g.mean (o.Z^j*(y K^i*G)) = 0 := by
  induction i generalizing j with
  | zero => rw [pow_zero,one_mul,h j (by omega)]
  | succ i ih =>
    rw [show o.Z^j*(y K^(i+1)*G) = o.Z^(j+1)*(y K^i*G)+
        along (C o.b*X+C o.s)*(o.Z^j*(y K^i*G)) by
      rw [pow_succ,pow_succ,Bud.Z,map_add,map_mul,along_C,along_X,along_C];ring]
    rw [map_add,g.mean_along,ih _ (by omega),ih _ (by omega),mul_zero,add_zero]

theorem weights (h : g.Against o G k) (b : Record P Q f J α) :
    InitialMoments (group f 3) (fun z => (border G).eval z*first f α z) k := by
  intro j hj
  have hh : (g.moment (y K^j*G)).coeff 6 = 0 := by
    have he := h.translated 0 j (by omega)
    rw [pow_zero,one_mul] at he
    rw [g.mean_eq,he,mul_zero,coeff_zero]
  rw [← hh]
  symm
  apply g.toInput.read (g.read _ _) (by decide)
  intro z hz v hv
  rw [(b.points z hz).base hv,map_mul,map_pow,border_y,eval_mul,eval_pow,eval_X,mul_assoc]

theorem divides (h : g.Against o G 5) (b : Record P Q f J α) :
    nodes (group f 3) ∣ border G := by
  refine sites_dvd (x := id) (s := group f 3)
    (fun i _ j _ hn => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn)) ?_
  intro z hz
  have he := five_null g.toInput.profile.1 (g.weights h b) hz
  exact (mul_eq_zero.mp he).resolve_right (b.points _ hz).first_ne

end Window

end J2.Twenty345.Reverse
