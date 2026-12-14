module

public import J2.Check.Modular

/-! # Kernel-checked modular left inverses for integer linear systems -/

@[expose] public section
noncomputable section
namespace J2.Check.LinearMod

abbrev Table := ℕ → ℕ → ℤ

def action {K : Type*} [CommRing K] (n : ℕ) (M : Table) (v : ℕ → K) (i : ℕ) :=
  ∑ j ∈ Finset.range n, (M i j:K)*v j

def packed (rows : ℕ → ℕ) : Table :=
  fun i j => ((rows i / 16^j) % 16 : ℕ)

def product (n : ℕ) (A B : Table) (i j : ℕ) :=
  ((List.range n).map (fun k => A i k*B k j)).sum

variable {K : Type*} [CommRing K] {n p : ℕ} {A B M : Table} {v : ℕ → K}

theorem action_comp (A B : Table) (n : ℕ) (v : ℕ → K) (i : ℕ) :
    action n A (action n B v) i = action n (product n A B) v i := by
  simp only [action,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [product,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,Int.cast_sum,
    Finset.sum_mul]
  exact Finset.sum_congr rfl (fun k _ => by rw [Int.cast_mul,mul_assoc])

variable [CharP K p]

theorem change {i : ℕ} (he : ∀ i j : Fin n, (A i j-B i j) % (p:ℤ) = 0)
    (hi : i < n) (v : ℕ → K) : action n A v i = action n B v i := by
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hu : (A i j:K) = (B i j:K) := by
    rw [← sub_eq_zero,← Int.cast_sub,CharP.intCast_eq_zero_iff _ p]
    exact Int.dvd_of_emod_eq_zero (he ⟨i,hi⟩ ⟨j,Finset.mem_range.mp hj⟩)
  rw [hu]

def identity : Table := fun i j => if j = i then 1 else 0

theorem injective (he : ∀ i j : Fin n, (M i j-B i j) % (p:ℤ) = 0)
    (hc : ∀ i j : Fin n, (product n A B i j-identity i j) % (p:ℤ) = 0)
    (hz : ∀ i < n, action n M v i = 0) : ∀ i < n, v i = 0 := by
  intro i hi
  have h₁ : action n A (action n B v) i = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [← change he hj' v,hz _ hj',mul_zero]
  rw [action_comp,change hc hi v] at h₁
  simpa [action,identity,hi] using h₁

end J2.Check.LinearMod
