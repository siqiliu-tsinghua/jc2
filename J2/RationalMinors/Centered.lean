module

public import J2.RationalMinors.Budget
public import J2.Residue.Mirror

/-! # Zero coefficients of principal Hankel determinants under translation -/

@[expose] public section
noncomputable section
namespace J2.RationalMinors
open Polynomial Residue Minors
open scoped Classical

variable {K : Type*} [Field K] {P Q B D : Plane K} {M L : ℕ → K[X]} {f g : K[X]}
    {m N d h i j : ℕ} {z : K}

theorem read_congr (t : Hankel.Read P Q B m N f) (u : Hankel.Read P Q D m N g)
    (he : border B = border D) : X^N ∣ f-g := by
  obtain ⟨R,t,rfl⟩ := t
  obtain ⟨S,u,rfl⟩ := u
  apply X_pow_dvd_iff.mpr
  intro k hk
  rw [coeff_sub,slice_coeff,slice_coeff,← entry_sub]
  exact x_dvd_entry (t.unique u he) hk _

theorem principal_congr (t : Minors.Table P Q B m N d M) (u : Minors.Table P Q D m N d L)
    (he : border B = border D) (hh : h ≤ d+1) (hi : i < N) :
    (principal M h).det.coeff i = (principal L h).det.coeff i :=
  coeff_congr (fun r s => read_congr (t (r.val+s.val) (by omega)) (u _ (by omega)) he) hi

/-- The changes of polynomial basis in the two directions preserve zero coefficients
through the precision shared by the two residue tables. -/
theorem centered_zero (t : Minors.Table P Q B m N d M)
    (u : Minors.Table (center z P) (center z Q) (center z B) m N d L)
    (hm : 0 < m) (hh : h ≤ d) (hi : i < N) :
    (principal M (h+1)).det.coeff i = 0 ↔ (principal L (h+1)).det.coeff i = 0 := by
  have tp : Minors.Table P Q B m N h M := fun j hj => t j (by omega)
  have up : Minors.Table (center z P) (center z Q) (center z B) m N h L :=
    fun j hj => u j (by omega)
  constructor
  · intro he
    obtain ⟨A,ha,hz⟩ := tp.change (Equiv.refl _) (fun r => (X-C z)^r.val)
      (fun r => by rw [natDegree_pow,natDegree_X_sub_C,mul_one]; omega)
    refine (coeff_congr (A := principal L (h+1)) (B := A) ?_ hi).trans (hz i he)
    intro r s
    have hw := (ha r s).centered hm z
    simp only [map_mul,map_pow,map_sub,vertical_X,vertical_C,center,subst_y,subst_C,
      add_sub_cancel_right,← pow_add] at hw
    exact read_congr (u (r.val+s.val) (by omega)) hw rfl
  intro he
  obtain ⟨A,ha,hz⟩ := up.change (Equiv.refl _) (fun r => (X+C z)^r.val)
    (fun r => by rw [natDegree_pow,natDegree_X_add_C,mul_one]; omega)
  refine (coeff_congr (A := principal M (h+1)) (B := A) ?_ hi).trans (hz i he)
  intro r s
  have hw := (t (r.val+s.val) (by omega)).centered hm z
  rw [map_mul,map_pow,show center z (y K) = y K+MvPolynomial.C z from subst_y ..] at hw
  have hv := ha r s
  simp only [map_pow,map_add,vertical_X,vertical_C,← pow_add] at hv
  exact read_congr hw hv rfl

end J2.RationalMinors
