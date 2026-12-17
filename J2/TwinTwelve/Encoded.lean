module

public import J2.TwinTwelve.Stretch
public import J2.Check.Labels

/-! # Prime labels for the two finite support polygons -/

@[expose] public section
noncomputable section
namespace J2.TwinTwelve
open Check

namespace Finite

variable {K : Type*} [Field K] {P Q : Plane K} {a b c d t u v z J L N : K}
    {p q l e i j : ℕ} {g r : K} {σ : ℕ → K}

def tag (e i j : ℕ) := label (8+208*(e-2)+13*i+j)

def within (p q e i j : ℕ) : Bool :=
  j ≤ 4*e && i ≤ e+j && p*i+q*j ≤ q*(4*e)

def column (p q e : ℕ) : Table := fun i j =>
  if i = 0 ∧ j = 4*e then (1,1) else if within p q e i j then (tag e i j,1) else (1,0)

def inputs (P Q : Plane K) (J L N a b c g r : K) (n : ℕ) :=
  if n = 0 then N else if n = 1 then a else if n = 2 then b else if n = 3 then c else
  if n = 4 then g else if n = 5 then r else if n = 6 then J else if n = 7 then L else
    entry (if n < 216 then P else Q) ((n-8)%208/13) ((n-8)%13)

def assign (P Q : Plane K) (J L N a b c g r : K) :=
  fun i => inputs P Q J L N a b c g r (decode i)

variable (P Q J L N a b c g r)

theorem read_label {i : ℕ} (hi : i < 512) :
    value (assign P Q J L N a b c g r) (label i) = inputs P Q J L N a b c g r i :=
  value_label _ hi

theorem read_tag (he : e = 2 ∨ e = 3) (hi : i ≤ 15) (hj : j ≤ 12) :
    value (assign P Q J L N a b c g r) (tag e i j) = entry (if e = 2 then P else Q) i j := by
  rw [tag,read_label _ _ _ _ _ _ _ _ _ _ (by omega),inputs]
  rcases he with rfl|rfl
  all_goals
    simp (disch := omega) only [ite_eq_left,ite_eq_right]
    congr 1 <;> omega

variable {P Q J L N a b c g r}

theorem head (h : TableEnd p q l e P) : entry P 0 (4*e) = 1 := by
  rw [← slice_coeff,h.monic.top,Polynomial.coeff_one,ite_eq_left rfl]

theorem outside (h : TableEnd p q l e P) (hw : ¬within p q e i j) : entry P i j = 0 := by
  by_contra hh
  have hv := MvPolynomial.mem_support_iff.mpr hh
  have ht := h.monic.bound _ hv
  have hs := h.right _ hv
  have hu := h.upper _ hv
  rw [wt_axis,idx_right] at ht
  rw [wt_dir,idx_left,idx_right] at hs hu
  simp only [within,Bool.and_eq_true,decide_eq_true_eq] at hw
  have : p*i+q*j ≤ q*(4*e) := by
    rw [Nat.mul_comm p,Nat.mul_comm q j]
    exact_mod_cast hu
  exact hw ⟨⟨by omega,by omega⟩,this⟩

theorem represents (he : e = 2 ∨ e = 3)
    (h : TableEnd p q l e (if e = 2 then P else Q)) :
    Represents (assign P Q J L N a b c g r) (column p q e) (if e = 2 then P else Q) := by
  intro i j
  rw [column]
  split
  · next hh =>
      obtain ⟨rfl,rfl⟩ := hh
      simp [head h,value_one]
  split
  · next hh =>
      simp only [within,Bool.and_eq_true,decide_eq_true_eq] at hh
      simp only [Int.cast_one,one_mul]
      exact read_tag _ _ _ _ _ _ _ _ _ _ he (by omega) (by omega)
  next hh => simp [outside h hh]

end Finite

end J2.TwinTwelve
