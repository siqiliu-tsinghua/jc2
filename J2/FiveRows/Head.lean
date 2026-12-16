module

public import J2.FiveRows.Angle

/-! # The initial rows for the square, cube and four moments -/

@[expose] public section
noncomputable section
namespace J2.FiveRows
open Polynomial Fold Good IsLocalRing

variable {K : Type*} [Field K] {T U : Board K} {f : K[X]} {b t u z : K}
    {r k m n : ℕ}
variable {O : ValuationSubring K} {x : K}

theorem outside (h : Rows T) (hc : ¬cell r k 0 = true) (hn : (roots r).length ≤ k) :
    Red O (T r k 0) (start r k) := by
  have he : T r k 0 = 0 := not_ne_iff.mp fun ht => hc (h.sparse r k 0 (Nat.zero_le _) ht)
  rw [he,start,List.getElem?_eq_none hn]
  simpa using Red.zero O

def testSquare (p : ℕ) (f g : ℕ → ℕ) (d : ℕ) :=
  (List.range (d+1)).all fun k => decide (
    ((List.range (k+1)).map fun i => (f i : ZMod p)*f (k-i)).sum = g k)

theorem red_square {p : ℕ} [CharP (ResidueField O) p] {F G : Series K}
    {a d : ℕ → ℕ} (hf : ∀ i, Red O (F i 0) (a i))
    (hs : FiveTable.square F k 0 = G k 0)
    (ht : testSquare p a d n = true) (hk : k ≤ n) :
    Red O (G k 0) (d k) := by
  have h := of_decide_eq_true (List.all_eq_true.mp ht k
    (List.mem_range.mpr (Nat.lt_succ_of_le hk)))
  rw [list_range] at h
  have he : (∑ i ∈ Finset.range (k+1), (a i : ResidueField O)*a (k-i)) = d k := by
    simpa only [map_natCast,map_mul,map_sum] using
      congrArg (ZMod.castHom (dvd_refl p) (ResidueField O)) h
  rw [← hs,← he]
  simp only [FiveTable.square,Fold.row,Fold.coeffs,Int.cast_one,one_mul,Nat.zero_add,
    Finset.sum_range_one,Nat.sub_zero]
  exact red_range fun i _ => (hf _).mul (hf _)

structure Initial (O : ValuationSubring K) (T : Board K) : Prop where
  root : ∀ k, Red O (T 5 k 0) (start 5 k)
  first : ∀ k, Red O (T 6 k 0) (start 6 k)
  second : ∀ k, Red O (T 7 k 0) (start 7 k)
  approx : ∀ r, 0 < r → r ≤ 4 → ∀ k, Red O (T r k 0) (start r k)

theorem Sheet.initial [CharP (ResidueField O) 199] (h : Sheet T f 1) (ha : AtAngle O f) :
    Initial O T := by
  have hh : ∀ k, Red O (T 5 k 0) (start 5 k) := by
    intro k
    by_cases hk : k ≤ 3
    · rw [h.root]; exact ha _ hk
    exact outside h.toRows (by rw [cell_spec]; omega) (by change 4 ≤ k; omega)
  have hp : ∀ k, Red O (T 6 k 0) (start 6 k) := by
    intro k
    by_cases hk : k ≤ 6
    · exact red_square (p := 199) hh (h.sq k _ (by decide)) (by decide +kernel) hk
    exact outside h.toRows (by rw [cell_spec]; omega) (by change 7 ≤ k; omega)
  have h₀ : T 6 0 0 = 1 := by
    rw [h.first,coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,h.base,one_pow,one_pow]
  have hg : Head (k := 9) 8 12 (T 6) (T 7) := by
    refine ⟨h₀,?_,fun k _ => by rw [h.fg k _ (by decide),ite_eq_right (by omega)]⟩
    rw [h.second,coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,h.base,one_pow,one_pow]
  refine ⟨hh,hp,?_,?_⟩
  · intro k
    by_cases hk : k ≤ 9
    · exact hg.reduce (p := 199) (by decide) (by decide) le_rfl
        (fun i _ => hp i) rfl (by decide +kernel) _ hk
    exact outside h.toRows (by rw [cell_spec]; omega) (by change 10 ≤ k; omega)
  intro r hr hr' k
  by_cases hk : k ≤ r
  · have ht : 6*r < Sixteen.precision r := by unfold Sixteen.precision; omega
    have hu := log_head (k := r) (r := r) (s := 8)
      ((h.low r hr hr').trans (one_pow r)) h₀
      (fun i hi => h.moments r hr hr' _ 0 (by omega) (by decide) (by omega))
    exact hu.reduce (p := 199) (by decide) (by omega) le_rfl
      (fun i _ => hp i) (by interval_cases r <;> rfl) (by interval_cases r <;> decide +kernel) _ hk
  exact outside h.toRows (by rw [cell_spec]; omega) (by
    interval_cases r <;> norm_num [roots] <;> omega)

end J2.FiveRows
