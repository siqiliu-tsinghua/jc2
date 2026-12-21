module

public import J2.ThreeNinetyOne.Eleven.SepticCut

/-! # Successive elimination with up to three weights -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

namespace Rise
open Check.LinearMod

/-- A row is deduced from a combination of the original rows plus arbitrary
multiples of the previously proved rows in each of the three columns.
The resulting combination has just one nonzero column. -/
structure Step where
  initial : ℕ
  prior : ℕ → ℕ
  side : ℕ
  row : ℕ

variable {r : ℕ} {m : ℕ → Table} {steps : ℕ → Step} {w x : ℕ → K}

def test (r : ℕ) (m : ℕ → Table) (steps : ℕ → Step) (i t j : ℕ) : Prop :=
  (product r (packed (fun l => (steps l).initial)) (m t) i j +
    product i (packed (fun l => (steps l).prior t)) (packed (fun l => (steps l).row)) i j -
    (if t = (steps i).side then packed (fun l => (steps l).row) i j else 0)) % 7 = 0

instance (r : ℕ) (m : ℕ → Table) (steps : ℕ → Step) (i t j : ℕ) :
    Decidable (test r m steps i t j) := by unfold test; infer_instance

def Valid (n r : ℕ) (m : ℕ → Table) (steps : ℕ → Step) (i : ℕ) : Prop :=
  (steps i).side < 3 ∧ ∀ t : Fin 3, ∀ j : Fin n, test r m steps i t j

instance (n r : ℕ) (m : ℕ → Table) (steps : ℕ → Step) (i : ℕ) :
    Decidable (Valid n r m steps i) := by unfold Valid; infer_instance

def Satisfies (n r : ℕ) (m : ℕ → Table) (w x : ℕ → K) : Prop :=
  ∀ i < r, ∑ t ∈ Finset.range 3, w t * action n (m t) x i = 0

theorem compose (B C : Table) (v : ℕ → K) (i n r : ℕ) :
    action r B (action n C v) i = action n (product r B C) v i := by
  simp only [action,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [product,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,Int.cast_sum,
    Finset.sum_mul]
  exact Finset.sum_congr rfl (fun k _ => by rw [Int.cast_mul,mul_assoc])

theorem weighted (hx : Satisfies n r m w x) (M : Table) (i : ℕ) :
    ∑ t ∈ Finset.range 3, w t * action n (product r M (m t)) x i = 0 := by
  have he : ∀ t, action n (product r M (m t)) x i = action r M (action n (m t) x) i :=
    fun t => (compose M (m t) x i n r).symm
  simp_rw [he]
  change ∑ t ∈ Finset.range 3, w t * (∑ j ∈ Finset.range r, (M i j:K) * action n (m t) x j) = 0
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun j hj => ?_)
  simp_rw [mul_left_comm (w _) ((M i j:ℤ):K)]
  rw [← Finset.mul_sum]
  exact mul_eq_zero_of_right _ (hx _ (Finset.mem_range.mp hj))

variable [CharP K 7]

theorem derive (hx : Satisfies n r m w x)
    (hc : Valid n r m steps i) (hw : w (steps i).side ≠ 0)
    (h : ∀ j < i, action n (packed (fun l => (steps l).row)) x j = 0) :
    action n (packed (fun l => (steps l).row)) x i = 0 := by
  let M := packed (fun l => (steps l).initial)
  let N := fun t => packed (fun l => (steps l).prior t)
  let L := packed (fun l => (steps l).row)
  have he (t : ℕ) (ht : t < 3) : action n (product r M (m t)) x i =
      if t = (steps i).side then action n L x i else 0 := by
    have hz : action n (product i (N t) L) x i = 0 := by
      rw [← compose]
      exact Finset.sum_eq_zero (fun j hj => by rw [h j (Finset.mem_range.mp hj),mul_zero])
    conv_lhs => rw [← add_zero (action _ _ _ i),← hz]
    simp only [action,← Finset.sum_add_distrib,← add_mul]
    have hu (j : ℕ) (hj : j < n) :
        (product r M (m t) i j:K)+(product i (N t) L i j:K) =
          ((if t = (steps i).side then L i j else 0 : ℤ):K) := by
      rw [← Int.cast_add,← sub_eq_zero,← Int.cast_sub,CharP.intCast_eq_zero_iff _ 7]
      exact Int.dvd_of_emod_eq_zero (hc.2 ⟨t,ht⟩ ⟨j,hj⟩)
    split
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [hu j (Finset.mem_range.mp hj),ite_eq_left (by assumption)]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    rw [hu j (Finset.mem_range.mp hj),ite_eq_right (by assumption),Int.cast_zero,zero_mul]
  have hv := weighted hx M i
  have he' : ∑ t ∈ Finset.range 3, w t * action n (product r M (m t)) x i =
      w (steps i).side * action n L x i := by
    rw [Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr hc.1)]
    · rw [he _ hc.1,ite_eq_left rfl]
    intro t ht hne
    rw [he _ (Finset.mem_range.mp ht),ite_eq_right hne,mul_zero]
  rw [he'] at hv
  exact (mul_eq_zero.mp hv).resolve_left hw

theorem eliminate (hx : Satisfies n r m w x)
    (hc : ∀ i : Fin (k+j), Valid n r m steps i)
    (hw : ∀ i : Fin (k+j), w (steps i).side ≠ 0)
    (hl : j ≤ n) (ht : ∀ i : Fin j, (steps (k+i.val)).row = 16^i.val) :
    ∀ i < j, x i = 0 := by
  have he (i : ℕ) (hi : i < k+j) :
      action n (packed (fun l => (steps l).row)) x i = 0 := by
    induction i using Nat.strong_induction_on with
    | h i ih => exact derive hx (hc ⟨i,hi⟩) (hw ⟨i,hi⟩) (fun t h => ih t h (by omega))
  intro i hi
  have ha := he (k+i) (by omega)
  rw [action,Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr (hi.trans_le hl))] at ha
  · have ht' : (steps (k+i)).row = 16^i := ht ⟨i,hi⟩
    simpa [packed,ht',Nat.div_self (by positivity : 0 < 16^i)] using ha
  intro t _ hne
  have ht' : (steps (k+i)).row = 16^i := ht ⟨i,hi⟩
  simp only [packed,ht']
  rcases hne.lt_or_gt with h|h
  · have hh : 16^i/16^t%16 = 0 := by
      rw [Nat.pow_div h.le (by decide : 0 < 16)]
      exact Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega))
    rw [hh,Nat.cast_zero,Int.cast_zero,zero_mul]
  rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 16) h)]
  simp

end Rise

end Septic

end J2.ThreeNinetyOne.Eleven
