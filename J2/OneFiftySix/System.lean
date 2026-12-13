module

public import J2.OneFiftySix.Scale
public import J2.Check.Labels

/-! # The coefficient equations below the two fixed leading rows -/

@[expose] public section
namespace J2.OneFiftySix
open Check MvPolynomial

def grid (e start : ℕ) (top : ℕ → ℤ) : Table := fun i j =>
  if i = e then (1,top j) else if i < e ∧ j ≤ 3*e then
    (label (start+(3*e+1)*i+j),1) else (1,0)

def system : System := fun i j =>
  let row := bracket (grid 2 1 topP) (grid 3 15 topQ) i j
  if i = 1 ∧ j = 2 then (label 0,1,1) :: row
  else if i = 4 ∨ j ≠ 1 then row else []

variable {K : Type*} [Field K] {P Q : Plane K} {k : K} {e : ℕ}

noncomputable def slots (P Q : Plane K) (k : K) (u : ℕ) : K :=
  if u = 0 then k else if u < 15 then entry P ((u-1)/7) ((u-1)%7)
  else entry Q ((u-15)/10) ((u-15)%10)

theorem Box.represents (h : Box P e) {σ : ℕ → K} {start : ℕ} {top : ℕ → ℤ}
    (ht : ∀ j, entry P e j = top j)
    (hs : ∀ i j, i < e → j ≤ 3*e → value σ (label (start+(3*e+1)*i+j)) = entry P i j) :
    Represents σ (grid e start top) P := by
  intro i j
  unfold grid
  split
  · subst i
    simp [value_one,ht]
  split
  · rename_i hi
    simp [hs i j hi.1 hi.2]
  · simp only [Int.cast_zero,zero_mul]
    by_cases hl : e < i
    · rw [← coeffX_coeff,h.left.coeffX_zero (by omega),Polynomial.coeff_zero]
    · rw [← slice_coeff,h.right.slice_zero (by omega),Polynomial.coeff_zero]

theorem Fixed.solution (h : Fixed P Q) :
    ∃ σ : ℕ → K, Solution σ system ∧ value σ (label 0) ≠ 0 := by
  obtain ⟨J,A,B,k,d,_,hk,he⟩ := h.eqn
  let σ := fun t => slots P Q k (decode t)
  have hv : value σ (label 0) = k := (value_label _ (by decide : 0 < 512)).trans rfl
  have hp : Represents σ (grid 2 1 topP) P := by
    apply h.first.represents h.top₁
    intro i j hi hj
    unfold σ
    rw [value_label _ (by omega),slots,ite_eq_right (by omega),ite_eq_left (by omega)]
    congr 1 <;> omega
  have hq : Represents σ (grid 3 15 topQ) Q := by
    apply h.second.represents h.top₂
    intro i j hi hj
    unfold σ
    rw [value_label _ (by omega),slots,ite_eq_right (by omega),ite_eq_right (by omega)]
    congr 1 <;> omega
  have eq : x K*y K*jac P Q =
      C J*(x K^5*y K^1)+C A*(x K^3*y K^1)+C B*(x K^2*y K^1)+
      C k*(x K^1*y K^2)+C d*(x K^1*y K^1) := by rw [he,source]; ring
  refine ⟨σ,fun i j => ?_,hv.trans_ne hk⟩
  simp only [system]
  split
  · rename_i hij
    obtain ⟨rfl,rfl⟩ := hij
    rw [show ∀ t : Row, rowValue σ ((label 0,1,1)::t) = k + rowValue σ t by
          intro t; simp [rowValue,hv,value_one],row_bracket hp hq,eq]
    simp only [entry_add,entry_monomial]
    norm_num
  split
  · rw [row_bracket hp hq,eq]
    simp only [entry_add,entry_monomial]
    split_ifs <;> first | omega | simp
  · simp [rowValue]

def Impossible (K : Type*) [Field K] : Prop :=
  ∀ {σ : ℕ → K}, Solution σ system → value σ (label 0) ≠ 0 → False

end J2.OneFiftySix
