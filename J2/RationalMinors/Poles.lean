module

public import J2.RationalMinors.Direction

/-! # Finite poles and the degree at infinity of a principal rational minor -/

@[expose] public section
noncomputable section
namespace J2.RationalMinors
open Polynomial Residue Minors

variable {K : Type*} [Field K] {P Q B R S T U V : Plane K}
    {f g p q A D : K[X]} {a b e r s t u v : ℤ} {i j h k m n l d E F N : ℕ}
    {I J : Fin h → ℕ} {M L : ℕ → K[X]}

theorem shifted (I J : Fin h → ℕ) (M : ℕ → K[X]) (z : K) :
    (block (fun i => (M i).comp (X+C z)) I J).det = (block M I J).det.comp (X+C z) :=
  (RingHom.map_det (compRingHom (X+C z) : K[X] →+* K[X]) (block M I J)).symm

theorem lowest (hf : f ≠ 0) (z : K) :
    (f.comp (X+C z)).coeff (f.rootMultiplicity z) ≠ 0 ∧
      ∀ l, (f.comp (X+C z)).coeff l ≠ 0 → (l:ℤ)*(-1) ≤ (f.rootMultiplicity z:ℤ)*(-1) := by
  rw [rootMultiplicity_eq_natTrailingDegree]
  refine ⟨coeff_natTrailingDegree_ne_zero.mpr (mt comp_X_add_C_eq_zero_iff.mp hf),?_⟩
  intro l hl
  have := natTrailingDegree_le_of_ne_zero hl
  omega

namespace Rows
variable (t₀ : Rows P Q m d A M)
include t₀
variable [CharZero K] [IsAlgClosed K]

theorem finite_mixed {z : K} (hj : Mixed P Q) (hy : Bound (axis 1) P m)
    (hd : A*slice P m ≠ 0) (hh : h ≤ d+1)
    (hn : (principal M h).det ≠ 0) (hz : (slice P m).rootMultiplicity z < m) :
    h*(A*slice P m).rootMultiplicity z*m ≤
      (principal M h).det.rootMultiplicity z*m+h*h*(slice P m).rootMultiplicity z := by
  let l := (slice P m).rootMultiplicity z
  have hle : (m:ℤ) ≤ m*m := le_mul_of_one_le_right (by omega) (by omega)
  let E := m*m-l
  have he : (E:ℤ) = (m:ℤ)*m-l := by
    unfold E
    rw [Nat.cast_sub (show l ≤ m*m by exact hz.le.trans (Nat.le_mul_of_pos_left m (by omega))),
      Nat.cast_mul]
  have ht := (lowest (right_ne_zero_of_mul hd) z).1
  rw [← slice_translateX] at ht
  have hD := lowest hd z
  rw [mul_comp,← slice_translateX] at hD
  have hI : ∀ i : Fin h, i.val ≤ d := fun i => by omega
  have hi := (lowest hn z).1
  rw [principal,← shifted] at hi
  have hw : Bound (dir (-1) m) (translateX z P) E := by rw [he]; exact hy.finite hz
  have hv := (t₀.translate z).estimate_mixed (hj.translate z) (hy.translateX_y z)
    (by omega) hw (by decide) (by rw [he,add_mul,neg_one_mul]; unfold l; omega)
    (by rw [he]; unfold l; ring) ht hD.1 hD.2 hI hI hi
  rw [he,cost_val] at hv
  unfold l at hv
  unfold principal
  zify
  linear_combination hv

theorem finite_powered {z : K} (hj : Powered P Q) (hy : Bound (axis 1) P m)
    (hd : A*slice P m ≠ 0) (hh : h ≤ d+1)
    (hn : (principal M h).det ≠ 0) (hz : (slice P m).rootMultiplicity z < m) :
    h*(A*slice P m).rootMultiplicity z*m ≤
      (principal M h).det.rootMultiplicity z*m+h*h*(slice P m).rootMultiplicity z :=
  t₀.finite_mixed hj.mixed hy hd hh hn hz

theorem finite {z : K} (hj : Keller P Q) (hy : Bound (axis 1) P m)
    (hd : A*slice P m ≠ 0) (hh : h ≤ d+1)
    (hn : (principal M h).det ≠ 0) (hz : (slice P m).rootMultiplicity z < m) :
    h*(A*slice P m).rootMultiplicity z*m ≤
      (principal M h).det.rootMultiplicity z*m+h*h*(slice P m).rootMultiplicity z :=
  t₀.finite_powered (linear hj) hy hd hh hn hz

theorem infinity_mixed (hj : Mixed P Q) (hy : Bound (axis 1) P m) (hm : 0 < m)
    (hd : A*slice P m ≠ 0) (hh : h ≤ d+1) (hn : (principal M h).det ≠ 0)
    (hk : (slice P m).natDegree = k*m) (hk' : 0 < k)
    (hw : Bound (dir 1 b) P E) (he : (k:ℤ)*m+m*b = E) :
    (principal M h).det.natDegree+k*h*h ≤ h*(A*slice P m).natDegree := by
  have hI : ∀ i : Fin h, i.val ≤ d := fun i => by omega
  have hle : (m:ℤ) ≤ k*m := le_mul_of_one_le_left (by omega) (by omega)
  have hv := t₀.estimate_mixed hj hy hm hw (by decide) (by rw [add_mul,one_mul,mul_comm b]; omega)
    (k := (slice P m).natDegree) (by rw [hk,Nat.cast_mul,mul_one,he])
    (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr (right_ne_zero_of_mul hd))
    (j := (A*slice P m).natDegree) (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hd)
    (fun l hl => by have := le_natDegree_of_ne_zero hl; omega)
    hI hI (i := (principal M h).det.natDegree)
    (by change (principal M h).det.coeff _ ≠ 0; rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hn)
  rw [cost_val,← he] at hv
  unfold principal at *
  zify
  apply le_of_mul_le_mul_right _ (Int.natCast_pos.mpr hm)
  linear_combination hv

theorem infinity_powered (hj : Powered P Q) (hy : Bound (axis 1) P m) (hm : 0 < m)
    (hd : A*slice P m ≠ 0) (hh : h ≤ d+1) (hn : (principal M h).det ≠ 0)
    (hk : (slice P m).natDegree = k*m) (hk' : 0 < k)
    (hw : Bound (dir 1 b) P E) (he : (k:ℤ)*m+m*b = E) :
    (principal M h).det.natDegree+k*h*h ≤ h*(A*slice P m).natDegree :=
  t₀.infinity_mixed hj.mixed hy hm hd hh hn hk hk' hw he

theorem infinity (hj : Keller P Q) (hy : Bound (axis 1) P m) (hm : 0 < m)
    (hd : A*slice P m ≠ 0) (hh : h ≤ d+1) (hn : (principal M h).det ≠ 0)
    (hk : (slice P m).natDegree = k*m) (hk' : 0 < k)
    (hw : Bound (dir 1 b) P E) (he : (k:ℤ)*m+m*b = E) :
    (principal M h).det.natDegree+k*h*h ≤ h*(A*slice P m).natDegree :=
  t₀.infinity_powered (linear hj) hy hm hd hh hn hk hk' hw he

end Rows

end J2.RationalMinors
