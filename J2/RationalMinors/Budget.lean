module

public import J2.RationalMinors.Origin

/-! # A global pole budget for a dense horizontal root and any number of light ones -/

@[expose] public section
noncomputable section
namespace J2.RationalMinors
open Polynomial Residue Minors

variable {K : Type*} [Field K] {P Q B R S T U V : Plane K}
    {f g p q A D : K[X]} {a b e r s t u v : ℤ} {i j h k m n l d E F N : ℕ}
    {I J : Fin h → ℕ} {M L : ℕ → K[X]}

/-- Summing the finite-place inequalities after clearing the common divisor.
Keeping the factor m avoids any rounding at the light places. -/
theorem budget [IsAlgClosed K] (hf : f ≠ 0) (hg : g ≠ 0) (hp : p ≠ 0)
    (hi : g.natDegree+k*h*h ≤ h*f.natDegree) (hk : p.natDegree = k*m)
    (hz : h*f.rootMultiplicity 0 ≤ g.rootMultiplicity 0+n)
    (ho : ∀ z : K, z ≠ 0 → h*f.rootMultiplicity z*m ≤
      g.rootMultiplicity z*m+h*h*p.rootMultiplicity z) :
    h*h*p.rootMultiplicity 0 ≤ n*m := by
  classical
  have hn := mul_ne_zero (pow_ne_zero (h*m) hf) (pow_ne_zero (h*h*p.rootMultiplicity 0)
    (X_ne_zero (R := K)))
  have hr := mul_ne_zero (pow_ne_zero m hg) (pow_ne_zero (n*m) (X_ne_zero (R := K)))
  have hs := mul_ne_zero hr (pow_ne_zero (h*h) hp)
  have hd : f^(h*m)*X^(h*h*p.rootMultiplicity 0) ∣ g^m*X^(n*m)*p^(h*h) := by
    apply (IsAlgClosed.splits _).dvd_of_roots_le_roots hn
    apply Multiset.le_iff_count.mpr
    intro z
    rw [count_roots,count_roots,rootMultiplicity_mul hn,rootMultiplicity_mul hs,
      rootMultiplicity_mul hr,order_pow hf,order_pow hg,order_pow hp,
      order_pow X_ne_zero,order_pow X_ne_zero]
    by_cases ht : z = 0
    · subst z
      rw [row_order_zero (X:K[X]),natTrailingDegree_X]
      linear_combination m*hz
    rw [rootMultiplicity_eq_zero (show ¬ (X:K[X]).IsRoot z by simpa [IsRoot] using ht)]
    linear_combination ho z ht
  have hv := natDegree_le_of_dvd hd hs
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    natDegree_mul hr (right_ne_zero_of_mul hs),
    natDegree_mul (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr),
    natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,natDegree_X,hk] at hv
  linear_combination hv + m*hi

theorem Rows.budget_mixed [CharZero K] [IsAlgClosed K] (t₀ : Rows P Q m d A M)
    (hj : Mixed P Q) (hy : Bound (axis 1) P m) (hm : 0 < m)
    (hd : A*slice P m ≠ 0) (hh : h ≤ d+1) (hn : (principal M h).det ≠ 0)
    (hk : (slice P m).natDegree = k*m) (hk' : 0 < k)
    (hw : Bound (dir 1 b) P E) (he : (k:ℤ)*m+m*b = E)
    (hl : ∀ z : K, z ≠ 0 → (slice P m).rootMultiplicity z < m)
    (hz : h*(A*slice P m).rootMultiplicity 0 ≤ (principal M h).det.rootMultiplicity 0+n) :
    h*h*(slice P m).rootMultiplicity 0 ≤ n*m :=
  RationalMinors.budget hd hn (right_ne_zero_of_mul hd)
    (t₀.infinity_mixed hj hy hm hd hh hn hk hk' hw he) hk hz
    (fun z h => t₀.finite_mixed hj hy hd hh hn (hl z h))

theorem Rows.budget_powered [CharZero K] [IsAlgClosed K] (t₀ : Rows P Q m d A M)
    (hj : Powered P Q) (hy : Bound (axis 1) P m) (hm : 0 < m)
    (hd : A*slice P m ≠ 0) (hh : h ≤ d+1) (hn : (principal M h).det ≠ 0)
    (hk : (slice P m).natDegree = k*m) (hk' : 0 < k)
    (hw : Bound (dir 1 b) P E) (he : (k:ℤ)*m+m*b = E)
    (hl : ∀ z : K, z ≠ 0 → (slice P m).rootMultiplicity z < m)
    (hz : h*(A*slice P m).rootMultiplicity 0 ≤ (principal M h).det.rootMultiplicity 0+n) :
    h*h*(slice P m).rootMultiplicity 0 ≤ n*m :=
  t₀.budget_mixed hj.mixed hy hm hd hh hn hk hk' hw he hl hz

theorem Rows.budget [CharZero K] [IsAlgClosed K] (t₀ : Rows P Q m d A M)
    (hj : Keller P Q) (hy : Bound (axis 1) P m) (hm : 0 < m)
    (hd : A*slice P m ≠ 0) (hh : h ≤ d+1) (hn : (principal M h).det ≠ 0)
    (hk : (slice P m).natDegree = k*m) (hk' : 0 < k)
    (hw : Bound (dir 1 b) P E) (he : (k:ℤ)*m+m*b = E)
    (hl : ∀ z : K, z ≠ 0 → (slice P m).rootMultiplicity z < m)
    (hz : h*(A*slice P m).rootMultiplicity 0 ≤ (principal M h).det.rootMultiplicity 0+n) :
    h*h*(slice P m).rootMultiplicity 0 ≤ n*m :=
  t₀.budget_powered (linear hj) hy hm hd hh hn hk hk' hw he hl hz

end J2.RationalMinors
