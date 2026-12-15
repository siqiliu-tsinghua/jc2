module

public import J2.Light.Pair
public import J2.Univariate.Orders

/-! # Root multiplicities before a common integral depth -/

@[expose] public section
noncomputable section
namespace J2.MomentLimit
open Polynomial Residue

variable {K : Type*} [Field K] {P Q B R S T : Plane K}
    {m k l a b E F i N : ℕ} {c : ℤ} {p q : Polynomial K}
variable {d : ℕ}

variable [CharZero K]

/-- Before the common depth d, positive layer heights have the same
ratio as the two initial multiplicities. -/
theorem joint_front_at {n : ℕ} (hp : Starts P m) (hq : Starts Q l)
    (hm : 0 < m) (hE : E = d*m) (hF : F = d*l)
    (hi : E+F < n+d) (hj : localJac E F P Q = x K^n*T) (hn : (border T).eval 0 ≠ 0)
    (ha : 0 < a) (hb : 0 < b) (hl : a*m < b*E)
    (hw : Bound (inward a b) P (-((a:ℤ)*m))) :
    Bound (inward a b) Q (-((a:ℤ)*l)) ∧
    ∀ z : K, l*(col (front P m a b)).rootMultiplicity z =
      m*(col (front Q l a b)).rootMultiplicity z := by
  let D : ℤ := (b:ℤ)*d-a
  have hD : 0 < D := by
    apply sub_pos.mpr
    exact_mod_cast Nat.lt_of_mul_lt_mul_right (show a*m < b*d*m by rwa [mul_assoc,← hE])
  have hm' : 0 < (m:ℤ) := by omega
  have hf := layer_of_top (hp.top hw) (E:ℤ)
  have he : (b:ℤ)*E + -((a:ℤ)*m) = D*m := by rw [hE,Nat.cast_mul]; unfold D; ring
  rw [he] at hf
  have hdeg : (col (front P m a b)).natDegree = m := by
    rw [← show border (reindex (inward a b) (-((a:ℤ)*m)) 1 P) = col (front P m a b)
      from hw.border_reindex 1]
    exact hp.column_degree ha hb hw
  obtain ⟨A,g,hg⟩ := layer_exists (a:ℤ) b (↑F) hq.nonzero
  have hv := hg.top.bound _ hq.mem
  rw [wt_inward,idx_left,idx_right,Nat.cast_zero,mul_zero,zero_add] at hv
  have hA : D*l ≤ A := by
    rw [hF,Nat.cast_mul] at hv
    unfold D
    linear_combination hv
  have hg' := hg.ne (by omega)
  have hg₀ : g.natDegree ≤ l := by
    obtain ⟨u,hu,hue⟩ := profile_hit (i := 1) (k := g.natDegree)
      (P := face (inward a b) (A-b*↑F) Q)
      (by rw [hg.row,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hg')
    have hh := (mem_face_iff.mp hu).2
    rw [wt_inward,hue] at hh
    apply Int.ofNat_le.mp
    apply le_of_mul_le_mul_left _ (Int.natCast_pos.mpr ha)
    have := mul_nonneg (Int.natCast_nonneg b) (Int.natCast_nonneg (u 0))
    omega
  have hr : RowRel (D*m) A (col (front P m a b)) g := by
    apply hf.rel hg (GD.unit_layer ha hb hn hj)
    have h₁ := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ m by omega) hD.le
    have h₂ := mul_lt_mul_of_pos_left (show (E:ℤ)+F-n < d by omega) (Int.natCast_pos.mpr hb)
    have h₃ := mul_nonneg hD.le (Int.natCast_nonneg l)
    dsimp [D] at *
    omega
  have hpos := mul_pos hD hm'
  have hd' : 0 < (col (front P m a b)).natDegree := by omega
  have hne := ne_zero_of_natDegree_gt hd'
  have he' := hr.degrees hpos hne hg' hd'
  rw [hdeg] at he'
  have hB : A = D*l := by
    refine le_antisymm ?_ hA
    apply le_of_mul_le_mul_right _ hm'
    rw [← he',mul_right_comm D (l:ℤ)]
    exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hg₀) hpos.le
  have hC : A-(b:ℤ)*F = -((a:ℤ)*l) := by
    rw [hB,hF,Nat.cast_mul]; unfold D; ring
  refine ⟨by rw [← hC]; exact hg.top.bound,fun z => ?_⟩
  have ho := hr.orders hpos hne hg' hd' z
  rw [hB,mul_assoc,mul_assoc] at ho
  have hrow := hg.row
  rw [hC] at hrow
  rw [← hrow] at ho
  exact_mod_cast (mul_left_cancel₀ hD.ne' ho).symm

theorem joint_front (hp : Starts P m) (hq : Starts Q l)
    (hm : 0 < m) (hd : 1 < d) (hE : E = d*m) (hF : F = d*l)
    (hj : localJac E F P Q = x K^(E+F-1)*T) (hn : (border T).eval 0 ≠ 0)
    (ha : 0 < a) (hb : 0 < b) (hl : a*m < b*E)
    (hw : Bound (inward a b) P (-((a:ℤ)*m))) :
    Bound (inward a b) Q (-((a:ℤ)*l)) ∧
    ∀ z : K, l*(col (front P m a b)).rootMultiplicity z =
      m*(col (front Q l a b)).rootMultiplicity z := by
  exact joint_front_at hp hq hm hE hF (by omega) hj hn ha hb hl hw

theorem proportions (hp : Starts P m) (hq : Starts Q l)
    (hm : 0 < m) (hd : 1 < d) (hE : E = d*m) (hF : F = d*l)
    (hj : localJac E F P Q = x K^(E+F-1)*T) (hn : (border T).eval 0 ≠ 0)
    (ha : 0 < a) (hb : 0 < b) (hl : a*m < b*E)
    (hw : Bound (inward a b) P (-((a:ℤ)*m))) (z : K) :
    ∃ n : ℕ, l*(col (front P m a b)).rootMultiplicity z = m*n := by
  exact ⟨_,(joint_front hp hq hm hd hE hF hj hn ha hb hl hw).2 z⟩

end J2.MomentLimit
