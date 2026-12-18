module

public import J2.RationalMinors.Cap
public import J2.RationalMinors.Shift

/-! # Polynomial shears preserve principal determinants through the available precision -/

@[expose] public section
noncomputable section
namespace J2.RationalMinors
open Polynomial Residue Minors
open scoped Classical

variable {K : Type*} [Field K] {P Q B D : Plane K} {M L : ℕ → K[X]} {f g : K[X]}
    {m N d h i j : ℕ} {z : K}

open Matrix Hankel

private def verticalRing : K[X][X] →+* Plane K := eval₂RingHom along.toRingHom (y K)

private theorem constants (p : K[X]) : verticalRing (C p) = along p := eval₂_C ..

private theorem variable_eq : verticalRing (K := K) X = y K := eval₂_X ..

private theorem weighted {f : K[X][X]} {F : Fin (d+1) → K[X]}
    (t : ∀ i, Read P (y K^(i:Fin (d+1)).val*Q) B m N (F i))
    (hf : f.natDegree ≤ d) :
    Read P (verticalRing f*Q) B m N (∑ i, (f.coeff i.val)*F i) := by
  have he : verticalRing f*Q = ∑ i : Fin (d+1),
      along (f.coeff i.val)*(y K^i.val*Q) := by
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hf)]
    rw [Fin.sum_univ_eq_sum_range (fun i => along (f.coeff i)*(y K^i*Q))]
    simp only [map_sum,Finset.sum_mul,map_mul,constants,map_pow,variable_eq,mul_assoc]
  rw [he]
  suffices ∀ s : Finset (Fin (d+1)),
      Read P (∑ i ∈ s, along (f.coeff i.val)*(y K^i.val*Q)) B m N
        (∑ i ∈ s, (f.coeff i.val)*F i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (t 0).scale 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (mult (t i) _).add ih

private theorem representation (p : K[X]) :
    translateY p (verticalRing (X-C p)) = y K := by
  have he (q : K[X]) : translateY p (along q) = along q := by
    unfold translateY
    induction q using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add,hf,hg]
    | monomial i c => simp [← C_mul_X_pow_eq_monomial]
  rw [map_sub,constants,variable_eq,map_sub,he,translateY,subst_y,add_sub_cancel_right]

theorem shear_coeff {p : K[X]} (t : Minors.Table P Q B m N d M)
    (u : Minors.Table (translateY p P) (translateY p Q) D m N d L)
    (hb : border (translateY p B) = border D) (hm : 0 < m) (hh : h ≤ d) (hi : i < N) :
    (principal M (h+1)).det.coeff i = (principal L (h+1)).det.coeff i := by
  let W := fun r : Fin (h+1) => (X-C p)^r.val
  have hw (r : Fin (h+1)) : (W r).natDegree = r.val := by
    unfold W
    rw [natDegree_pow,natDegree_X_sub_C,mul_one]
  let U := Matrix.of fun r s : Fin (h+1) => (W r).coeff s.val
  have hu : U.det = 1 := by
    have ht : U.IsLowerTriangular := by
      intro r s hs
      exact coeff_eq_zero_of_natDegree_lt (by rw [hw]; exact hs)
    rw [det_of_isLowerTriangular _ ht]
    apply Finset.prod_eq_one
    intro r _
    change (W r).coeff r.val = 1
    rw [← hw r,coeff_natDegree]
    exact ((monic_X_sub_C p).pow _).leadingCoeff
  let A := principal M (h+1)
  have hA : (U*A*Uᵀ).det = A.det := by rw [det_mul,det_mul,det_transpose,hu,one_mul,mul_one]
  rw [← show (U*A*Uᵀ).det = (principal M (h+1)).det from hA]
  refine coeff_congr ?_ hi
  intro r s
  have h₁ (j : Fin (h+1)) : Read P
      (y K^j.val*(verticalRing (W r)*Q)) B m N ((U*A) r j) := by
    rw [mul_left_comm,Matrix.mul_apply]
    exact weighted (F := fun i => M (i.val+j.val)) (fun i => by
      rw [← mul_assoc,← pow_add]
      exact t _ (by omega)) (by rw [hw]; omega)
  have h₂ := weighted h₁ (f := W s) (by rw [hw]; omega)
  have h₃ := moved h₂ hm p
  simp only [W,map_pow,map_mul,representation,← mul_assoc,← pow_add] at h₃
  rw [Matrix.mul_apply]
  simp only [transpose_apply]
  have hr := read_congr h₃ (u (s.val+r.val) (by omega)) hb
  rw [add_comm s.val r.val] at hr
  rw [show (∑ j, (U*A) r j * U s j) = ∑ j, (W s).coeff j.val * (U*A) r j from
    Finset.sum_congr rfl fun j _ => mul_comm _ _]
  exact hr

theorem Cap.shear {p : K[X]} {w k e : ℕ} (hc : Cap m w k e N d M)
    (t : Minors.Table P Q B m N d M)
    (u : Minors.Table (translateY p P) (translateY p Q) D m N d L)
    (hb : border (translateY p B) = border D) (hm : 0 < m) :
    Cap m w k e N d L := by
  rintro (_|h) i n hh hs hi he hn hv
  · omega
  rw [← shear_coeff t u hb hm (by omega) hi]
  apply hc hh hs hi he hn
  refine X_pow_dvd_iff.mpr fun j hj => ?_
  rw [shear_coeff t u hb hm (by omega) (hj.trans hi)]
  exact X_pow_dvd_iff.mp hv _ hj

end J2.RationalMinors
