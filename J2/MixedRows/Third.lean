module

public import J2.MixedRows.Head

/-! # The descending companion calculation at the mixed place -/

@[expose] public section
noncomputable section
namespace J2.MixedRows
open Polynomial Fold Good IsLocalRing

variable {K : Type*} [Field K] {T U V : Board K} {f : K[X]} {b t u z : K}
    {r k m n : ℕ}
variable {O : ValuationSubring K} {a : K}

open FiveRows (weight rest head third_ok testThird)

theorem Rows.descend (h : Rows T) (k : ℕ) :
    weight k (head (T 8))*T 10 k 0 = rest k (head (T 8)) (head (T 9)) (head (T 10)) := by
  have he := h.fd (k+6) 0 (by decide)
  simp only [Fold.row,Fold.coeffs,Nat.zero_add,Finset.sum_range_one,Nat.sub_zero] at he
  rw [← Finset.sum_subset (Finset.range_mono (by omega : 6+1 ≤ k+6+1)),Finset.sum_range_succ,
    Nat.add_sub_cancel] at he
  · exact eq_sub_iff_add_eq'.mpr he
  intro i _ hi
  rw [Finset.mem_range] at hi
  have hf : T 8 i 0 = 0 := not_ne_iff.mp fun hn => by
    have hh := cell_spec.mp (h.sparse 8 i 0 (fun _ => by decide) hn)
    omega
  rw [hf,mul_zero,zero_mul]

theorem Initial.third [CharP (ResidueField O) 103] (g : Initial O T) (h : Rows T) :
    ∀ k, Red O (T 10 k 0) (start 10 k) := by
  intro k
  induction ht : 15-k using Nat.strong_induction_on generalizing k with
  | h i ih =>
    by_cases hk : k ≤ 14
    · have hw := (Red.int O (jacWeight 8 18 6 0 k 0)).mul (g.first 6)
      have hn := third_ok (K := ResidueField O) (p := 103) (f := start 8) (g := start 9)
        (d := start 10) (by decide +kernel) hk
      refine Red.solve ?_ hw hn.1 (h.descend k) hn.2
      unfold rest head
      refine Red.sub ?_ (red_range (n := 5) ?_)
      · split
        · exact (Red.ofNat O 2).mul (g.second _)
        exact Red.zero O
      intro j hj
      exact ((Red.int O _).mul (g.first j)).mul (ih _ (by omega) _ rfl)
    exact outside h (by rw [cell_spec]; omega) (by change 15 ≤ k; omega)

theorem Initial.all [CharP (ResidueField O) 103] (g : Initial O T) (h : Rows T) :
    ∀ r k, Red O (T r k 0) (start r k) := by
  intro r k
  by_cases hr : r ≤ 10
  · interval_cases r
    · exact outside h (by rw [cell_spec]; omega) (by change 0 ≤ k; omega)
    all_goals first | exact g.approx _ (by decide) (by decide) _ |
      exact g.first _ | exact g.second _ | exact g.third h _
  apply outside h (by rw [cell_spec]; omega)
  unfold roots
  split <;> first | omega | exact Nat.zero_le _

end J2.MixedRows
