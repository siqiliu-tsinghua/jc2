module

public import J2.DoubleOctuple.Curve

/-! # Dividing by the fitted quadratic with its weighted degree bound -/

@[expose] public section
noncomputable section
namespace J2.DoubleOctuple
open Polynomial Residue FourClusters

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H G R S T : Plane K} {f L A B D u p : K[X]} {z w a b c J v : K} {i j k n m l N : ℕ}

def quad (p : K[X]) : Plane K := y K^2-along p

omit [IsAlgClosed K]

omit [CharZero K] in
theorem monic (p : K[X]) : MonicY (quad p) 2 := by
  refine ⟨(bound_y_pow K 2).sub ((along_bound p).mono (by decide)),?_⟩
  simp [quad,slice_sub,slice_y_pow,slice_along]

omit [CharZero K] in
theorem quad_bound (hp : p.natDegree ≤ 4) : Level (dir 1 2) (quad p) 2 :=
  ((bound_y K (dir 1 2)).pow 2).sub (along_degree hp _)

omit [CharZero K] in
theorem linear (h : Low R 2) : R = along (slice R 0)+along (slice R 1)*y K := by
  apply slice_ext
  intro j
  rw [slice_add,slice_along,← pow_one (y K),slice_along_term]
  match j with
  | 0 => simp
  | 1 => simp
  | j+2 => rw [low_iff.mp h (j+2) (by omega)]; simp

omit [CharZero K] in
theorem divide (hp : p.natDegree ≤ 4) (hP : Level (dir 1 2) P m) (hm : 2 ≤ m) :
    ∃ (U : Plane K) (A B : K[X]), P = quad p*U+(along A+along B*y K) ∧
      Level (dir 1 2) U (m-2) ∧ A.natDegree ≤ 2*m ∧ B.natDegree ≤ 2*m-2 := by
  have hP' : Bound (dir 1 2) P (m*↑(2:ℕ)) := hP
  obtain ⟨U,R,he,hr,hU,hR⟩ := (monic p).divide_level (by decide) (quad_bound hp)
    hP (A := m) le_rfl (hP'.axis_of_level (by decide))
  refine ⟨U,_,_,he.trans (congrArg (quad p*U+·) (linear hr)),?_,
    hR.slice_degree (by norm_num [dir_one]; omega),hR.slice_degree (by norm_num [dir_one]; omega)⟩
  rw [Level,dir_one,Nat.cast_sub hm]
  exact hU

omit [CharZero K] in
theorem small (h : X^n ∣ A) (ha : A.natDegree < n) : A = 0 := by
  by_contra hn
  have he := (monic_X_pow n).natDegree_le_of_dvd hn h
  rw [natDegree_X_pow] at he
  exact ha.not_ge he

theorem remainder (hu : u.eval 0 ≠ 0) (hl : X^n ∣ u^2-p)
    (hp : p.natDegree ≤ 4) (hP : Level (dir 1 2) P m) (hm : 2 ≤ m) (hn : 2*m-2 < n)
    (ha : X^n ∣ atCurve u P) (hb : X^n ∣ atCurve (-u) P) :
    ∃ (U : Plane K) (A : K[X]), P = quad p*U+along A ∧
      Level (dir 1 2) U (m-2) ∧ A.natDegree ≤ 2*m ∧ X^n ∣ A := by
  obtain ⟨U,A,B,he,ht,hA,hB⟩ := divide hp hP hm
  rw [he] at ha hb
  simp only [quad,map_add,map_mul,map_sub,map_pow,atCurve_y,atCurve_along,neg_sq,mul_neg,
    ← sub_eq_add_neg] at ha hb
  replace ha := (dvd_add_right (dvd_mul_of_dvd_left hl _)).mp ha
  replace hb := (dvd_add_right (dvd_mul_of_dvd_left hl _)).mp hb
  have hh : X^n ∣ B*(u+u) := by
    convert dvd_sub ha hb using 1
    ring
  have hc : IsCoprime X (u+u) := by
    simpa using (coprime_linear (z := 0) (v := u+u) (by rw [eval_add,← two_mul]; exact mul_ne_zero (by norm_num) hu))
  have h₀ := small (hc.pow_left.dvd_of_dvd_mul_right hh) (hB.trans_lt hn)
  rw [h₀,map_zero,zero_mul,add_zero] at he
  rw [h₀,zero_mul,add_zero] at ha
  exact ⟨U,A,he,ht,hA,ha⟩

end J2.DoubleOctuple
