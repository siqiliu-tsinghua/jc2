module

public import J2.DoubleTests.Weights
public import J2.GD.Count

/-! # Many residue tests from the full widths at all reverse roots -/

@[expose] public section
noncomputable section
namespace J2.DoubleTests
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R G : Plane K} {f : Polynomial K} {J z v : K}
    {m n r s D B c γ N i j a b l E F L H : ℕ}

/-- At every reverse root of order k, all terms above the line of
intercepts k and L have disappeared in the inward direction. -/
def Width (P : Plane K) (L : ℕ) : Prop :=
  ∀ z k, 0 < k → (border P).rootMultiplicity z = k →
    Bound (inward L k) (center z P) (-((L:ℤ)*k))

omit [CharZero K] [IsAlgClosed K] in
theorem Width.kill {k : ℕ} {t : ℤ} (h : Width P L) (hL : 0 < L)
    (hv : WeightedPole P G L t z k)
    (hg : (y K - MvPolynomial.C z)^(t.toNat*k/L) ∣ G) : False := by
  have hpos := hv.pos
  refine hv.kill hL hpos (le_of_eq (mul_comm ..)) (h z _ hpos hv.order)
    (r := L*(t.toNat*k/L)) ?_ ?_
  · have hh := map_dvd (zoom L k) (map_dvd (center z) hg)
    simp only [center,zoom,map_pow,map_sub,subst_y,subst_C,add_sub_cancel_right,
      mul_pow,← pow_mul] at hh
    exact dvd_trans (dvd_mul_right _ _) hh
  · have ht : 0 < t := pos_of_mul_pos_left ((Int.natCast_pos.mpr hL).trans_le hv.weight)
      (Int.natCast_nonneg _)
    have hn := Nat.lt_mul_div_succ (t.toNat*k) hL
    rw [Nat.mul_add,Nat.mul_one] at hn
    have hj := Int.ofNat_lt.mpr hn
    rw [Nat.cast_mul,Int.toNat_of_nonneg ht.le,Nat.cast_add] at hj
    apply lt_of_lt_of_le _ (Int.natCast_nonneg _)
    rw [mul_comm (k:ℤ) t]
    exact mul_neg_of_neg_of_pos (by omega) (Int.natCast_pos.mpr hpos)

open scoped Classical in
omit [CharZero K] in
theorem Width.weights {t : ℤ} (h : Width P L) (hL : 0 < L) (hg : 0 < γ)
    (hm : MonicY P m) (ht : t.toNat*m < (j+1)*L) :
    ∃ G : Plane K, Level (dir 1 γ) G j ∧ border G = X^j ∧
      ∀ z k, WeightedPole P (invert γ j G) L t z k → False := by
  let S := (border P).roots.toFinset
  let e := fun z => t.toNat*(border P).rootMultiplicity z/L
  have hs : ∑ z ∈ S, e z ≤ j := by
    have hh : (∑ z ∈ S, e z)*L < (j+1)*L := by
      rw [Finset.sum_mul]
      apply lt_of_le_of_lt _ ht
      rw [← hm.border_degree,← GD.degree_sum,Finset.mul_sum]
      exact Finset.sum_le_sum fun z _ => Nat.div_mul_le_self _ _
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right hh)
  obtain ⟨G,h₁,h₂,h₃⟩ := DoubleTests.weights hg S e hs
  refine ⟨G,h₁,h₂,?_⟩
  intro z k hv
  apply h.kill hL hv
  rw [← hv.order]
  exact h₃ z ((GD.root_mem hm.border_ne).mpr (hv.order.symm ▸ hv.pos))

theorem wide (h : Table P Q R m n γ) (s : Source P Q E F c) (hm : 0 < m)
    (hg : 0 < γ) (hc : γ ≤ c) (hc' : c ≤ E+F) (hL : E+L = m*γ) (hH : F+H = n*γ)
    (hw : Width (invert γ m P) L) (hl : 0 < L)
    (ht : (↑((j+1)*γ:ℕ)+(F:ℤ)-E-i).toNat*m < (j+1)*L) (N : ℕ) :
    Test P Q m N i j := by
  obtain ⟨G,hG,h₀,kill⟩ := hw.weights hl hg (h.monic.invert h.first) ht
  exact test h s hm hg hc hc' hL hH hG h₀ kill N

end J2.DoubleTests
