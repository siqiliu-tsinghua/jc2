module

public import J2.RationalMinors.Ramified
import J2.RationalMinors.Extreme
import J2.Cover.Orbit

/-! # A single horizontal root with a possibly nonintegral degree ratio -/

@[expose] public section
noncomputable section
namespace J2.RationalMinors
open Polynomial Residue Minors

variable {K : Type*} [Field K] {P Q B R S T U V : Plane K}
    {f g p q A D : K[X]} {a b e r s t u : ℤ} {i j h k m n l d E F N v : ℕ}
    {I J : Fin h → ℕ} {M L : ℕ → K[X]}

variable [CharZero K] [IsAlgClosed K]

theorem Rows.single_budget (t₀ : Rows P Q m d A M)
    (hj : Powered P Q) (hy : Bound (axis 1) P m) (hm : 0 < m)
    (hd : A*slice P m ≠ 0) (hh : h ≤ d+1) (hn : (principal M h).det ≠ 0)
    (hk : (slice P m).natDegree = k) (hk' : m ≤ k)
    (hw : Bound (dir 1 1) P ↑(k+m:ℕ)) (ho : (slice P m).rootMultiplicity 0 = k)
    (hz : h*(A*slice P m).rootMultiplicity 0 ≤ (principal M h).det.rootMultiplicity 0+n) :
    h*h*k ≤ n*m := by
  have hs := single hd hn hz (by
    intro z hne
    have hu := Cover.two_orders (right_ne_zero_of_mul hd) hne
    rw [hk,ho] at hu
    have h₀ : (slice P m).rootMultiplicity z = 0 := by omega
    have he := t₀.finite_powered hj hy hd hh hn (h₀.trans_lt hm)
    rw [h₀,mul_zero,add_zero] at he
    exact le_of_mul_le_mul_right he hm)
  have hI : ∀ i : Fin h, i.val ≤ d := fun i => by omega
  have hv := t₀.estimate_powered hj hy hm hw (by decide) (by omega)
    (k := (slice P m).natDegree) (by rw [hk]; omega)
    (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr (right_ne_zero_of_mul hd))
    (j := (A*slice P m).natDegree) (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hd)
    (fun l hl => by have := le_natDegree_of_ne_zero hl; omega)
    hI hI (i := (principal M h).det.natDegree)
    (by change (principal M h).det.coeff _ ≠ 0; rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hn)
  rw [cost_val,Nat.cast_add] at hv
  unfold principal at *
  zify at hs ⊢
  linear_combination hv + (m:ℤ)*hs

variable {p q e u : ℕ}

theorem cap_single (hv' : 0 < v) (hj : Powered P Q) (hy : Bound (axis 1) P m) (hm : 0 < m)
    (hp : Bound (dir (-(v:ℤ)) u) P p) (hq : Bound (dir (-(v:ℤ)) u) Q q)
    (ht : (slice (reindex (dir (-(v:ℤ)) u) p 1 P) m).eval 0 = 1)
    (hu : slice P m ≠ 0) (hk : (slice P m).natDegree = k) (hk' : m ≤ k)
    (hw : Bound (dir 1 1) P ↑(k+m:ℕ))
    (hw' : (slice P m).rootMultiplicity 0 = k) (he : p+e = q)
    (t : Minors.Table (reindex (dir (-(v:ℤ)) u) p 1 P) (reindex (dir (-(v:ℤ)) u) q 1 Q)
      B m N d L) (ht' : border B = border (reindex (dir (-(v:ℤ)) u) p 1 P)) :
    Cap m (v*k) u e N d L := by
  intro h i n _ hs hi ha hn hv
  by_contra hne
  obtain ⟨A,M,hA,hh⟩ := rows (Q := Q) hy hm hu d
  have hd := mul_ne_zero hA hu
  obtain ⟨hn',ho⟩ := hh.origin_ramified hv' hy hm hp hq ht hd (h := h) (n := N) (l := i) hs (by
    intro B' L' u hu'
    have eq (j : ℕ) (hj : j < N) := principal_congr t u (ht'.trans hu'.symm) hs hj
    exact ⟨X_pow_dvd_iff.mpr fun j hj =>
      (eq j (hj.trans hi)).symm.trans (X_pow_dvd_iff.mp hv j hj), (eq i hi).symm.trans_ne hne⟩)
  have hr : (q:ℤ)-p = e := by omega
  rw [hr] at ho
  have hlim := hh.single_budget hj hy hm hd hs hn' hk hk' hw hw' (n := n/v) (by
    apply Nat.sub_le_iff_le_add'.mp
    apply (Nat.le_div_iff_mul_le hv').mpr
    rw [Nat.sub_mul,Nat.sub_le_iff_le_add]
    zify at ha ⊢
    nlinarith only [ho,ha])
  apply hn.not_ge
  nlinarith only [Nat.mul_le_mul_left v hlim, Nat.mul_le_mul_right m (Nat.mul_div_le n v)]

end J2.RationalMinors
