module

public import J2.Orbit360.Board
public import J2.Orbit360.AngleRoot

/-! # Reading angular entries from bilinear rows -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Check

namespace Board
variable {K : Type*} [Field K] {P Q E G U L A : Plane K} {F D : K[X]}
    {J z p e : K} {σ : ℕ → K} {f g : Grid}
    {i j k l m n r s : ℕ}

structure Reads (σ : ℕ → K) (E G U L A : Plane K) (F D : K[X]) (J z p e : K) : Prop where
  left : ∀ i ≤ 4, ∀ j, value σ (pi i j) = entry E i j
  right : ∀ i ≤ 4, ∀ j, value σ (qi i j) = entry G i j
  first : ∀ i ≤ 4, ∀ j ≤ 3, value σ (ui i j) = entry U i j
  second : ∀ i ≤ 4, ∀ j ≤ 5, value σ (li i j) = entry L i j
  third : ∀ i ≤ 4, ∀ j ≤ 5, value σ (ai i j) = entry A i j
  power : ∀ i ≤ 4, ∀ j ≤ 5, value σ (hi i j) = entry (E^2) i j
  square : ∀ i ≤ 4, ∀ j ≤ 5, value σ (bi i j) = entry (G^2) i j
  base : ∀ i ≤ 4, value σ (fi i) = F.coeff i
  quad : ∀ i ≤ 4, value σ (si i) = (F^2).coeff i
  delta : ∀ i ≤ 4, value σ (di i) = D.coeff i
  jv : value σ jac = J
  zv : value σ key = z
  pv : value σ param = p
  ev : value σ defect = e

theorem atom_value (σ : ℕ → K) (x y : ℕ) (t : ℤ) :
    rowValue σ (atom x y t) = t * value σ x * value σ y := by
  unfold atom
  split
  · rename_i h
    rcases h with rfl|rfl|rfl <;> simp [value,rowValue]
  simp [rowValue]

theorem equation_value (σ : ℕ → K) (r : Row) (c : ℕ) :
    rowValue σ (equation r c) = rowValue σ r - value σ c := by
  rw [equation,show rowValue σ (r ++ atom c 1 (-1)) = rowValue σ r + rowValue σ (atom c 1 (-1))
    by simp [rowValue],atom_value,value_one]
  simp [sub_eq_add_neg]

theorem mix_value (hf : ∀ i ≤ n, ∀ j ≤ k, value σ (f i j) = entry P i j)
    (hg : ∀ i ≤ n, ∀ j ≤ k, value σ (g i j) = entry Q i j) (t : ℕ → ℕ → ℤ) :
    rowValue σ (mix f g n k t) =
      ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (k+1),
        (t i j:K)*entry P i j*entry Q (n-i) (k-j) := by
  simp only [mix,row_range,atom_value]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [hf i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) j
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),hg _ (Nat.sub_le _ _) _ (Nat.sub_le _ _)]

theorem mix_unit (hf : ∀ i ≤ n, ∀ j ≤ k, value σ (f i j) = entry P i j)
    (hg : ∀ i ≤ n, ∀ j ≤ k, value σ (g i j) = entry Q i j) (c : ℤ) :
    rowValue σ (mix f g n k fun _ _ => c) = c*entry (P*Q) n k := by
  rw [mix_value hf hg,entry_mul]
  simp only [Finset.mul_sum,mul_assoc]

theorem Reads.jacobian (h : Reads σ E G U L A F D J z p e)
    (hp : Profile E G U L A J F D) (hn : n ≤ 4) (k : ℕ) :
    rowValue σ (jacobian n k) = 0 := by
  rw [Board.jacobian,equation_value,mix_value
    (P := E) (fun i hi j _ => h.left i (by omega) j)
    (Q := G) (fun i hi j _ => h.right i (by omega) j)]
  have he := hp.jac n k
  unfold Orbit360.bracket at he
  push_cast at he ⊢
  rw [he]
  split
  · rw [h.jv,sub_self]
  simp [value]

theorem scalar_value {f g : ℕ → ℕ} {A B : K[X]} (hf : ∀ i ≤ n, value σ (f i) = A.coeff i)
    (hg : ∀ i ≤ n, value σ (g i) = B.coeff i) (t : ℕ → ℤ) :
    rowValue σ (scalar f g n t) =
      ∑ i ∈ Finset.range (n+1), (t i:K)*A.coeff i*B.coeff (n-i) := by
  simp only [scalar,row_range,atom_value]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hf _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),hg _ (Nat.sub_le _ _)]

theorem scalar_unit {f g : ℕ → ℕ} {A B : K[X]} (hf : ∀ i ≤ n, value σ (f i) = A.coeff i)
    (hg : ∀ i ≤ n, value σ (g i) = B.coeff i) :
    rowValue σ (scalar f g n fun _ => 1) = (A*B).coeff n := by
  rw [scalar_value hf hg,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => A.coeff i*B.coeff j)]
  simp

theorem mean_coeff (F D : K[X]) (n : ℕ) :
    (mean F D).coeff n =
      ∑ i ∈ Finset.range (n+1), (3*(↑(n-i:ℕ):K)-30-2*i)*(F^3).coeff i*D.coeff (n-i) := by
  have hx (V : K[X]) (n : ℕ) : (X*derivative V).coeff n = n*V.coeff n := by
    cases n with
    | zero => simp
    | succ n => rw [coeff_X_mul,coeff_derivative,mul_comm];simp
  have hc (V W : K[X]) : (V*W).coeff n =
      ∑ i ∈ Finset.range (n+1), V.coeff i*W.coeff (n-i) := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => V.coeff i*W.coeff j)]
  have he : mean F D = 3*(F^3*(X*derivative D))-30*(F^3*D)-2*(X*derivative (F^3)*D) := by
    norm_num [mean,derivative_pow,map_ofNat]
    ring
  rw [he,coeff_sub,coeff_sub]
  rw [coeff_ofNat_mul,coeff_ofNat_mul,coeff_ofNat_mul,hc (F^3) _,hc (F^3) _,hc (X*_) _]
  simp only [hx,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end Board

end J2.Orbit360
