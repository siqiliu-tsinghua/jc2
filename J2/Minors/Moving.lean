module

public import J2.Minors.Weights
public import J2.Trace.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Hankel matrices in a polynomial basis that moves with X -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Matrix Residue Hankel

variable {K : Type*} [Field K] {P Q B W : Plane K}
    {m N d : ℕ} {M : ℕ → K[X]} {f : K[X]}

theorem Hankel.Read.along_mul (t : Read P Q B m N f) (p : K[X]) :
    Read P (along p*Q) B m N (p*f) := by
  obtain ⟨R,t,rfl⟩ := t
  refine ⟨along p*R,?_,slice_along_mul ..⟩
  obtain ⟨V,H,Z,T,hc,hp,hq⟩ := t.data
  refine ⟨t.monic,((along_bound p).mul t.low).mono (by omega),V,along p*H,Z,along p*T,hc,hp,?_⟩
  linear_combination along p*hq

namespace Minors

theorem weighted_plane {F : Fin (d+1) → K[X]}
    (t : ∀ i, Read P (y K^(i:Fin (d+1)).val*Q) B m N (F i))
    (hw : Low W (d+1)) :
    Read P (W*Q) B m N (∑ i, slice W i.val*F i) := by
  have he : W*Q = ∑ i : Fin (d+1), along (slice W i.val)*(y K^i.val*Q) := by
    conv_lhs => lhs; rw [Trace.expand hw]
    rw [Fin.sum_univ_eq_sum_range (fun i => along (slice W i)*(y K^i*Q))]
    simp only [Finset.sum_mul,mul_assoc]
  rw [he]
  suffices ∀ s : Finset (Fin (d+1)),
      Read P (∑ i ∈ s, along (slice W i.val)*(y K^i.val*Q)) B m N
        (∑ i ∈ s, slice W i.val*F i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (t 0).scale 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact ((t i).along_mul _).add ih

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Independence only needs to hold after setting X = 0. -/
def FreeBorder (w : ι → Plane K) : Prop :=
  ∀ v : ι → K, (∑ i, C (v i)*border (w i)) = 0 → ∀ i, v i = 0

omit [DecidableEq ι] in
private theorem unit_basis (e : ι ≃ Fin (d+1)) (w : ι → Plane K)
    (hw : ∀ r, Low (w r) (d+1)) (hf : FreeBorder w) :
    let V := Matrix.of fun r j : Fin (d+1) => slice (w (e.symm r)) j.val
    V.det.eval 0 ≠ 0 := by
  let V : Matrix (Fin (d+1)) (Fin (d+1)) K :=
    .of fun r j => (border (w (e.symm r))).coeff j.val
  have hinj : Function.Injective V.vecMul := by
    intro u v huv
    have hv : (∑ i, C (u (e i)-v (e i))*border (w i)) = 0 := by
      ext j
      rw [finsetSum_coeff,coeff_zero]
      simp only [coeff_C_mul,sub_mul,Finset.sum_sub_distrib,sub_eq_zero]
      by_cases hj : j < d+1
      · have h := congrFun huv ⟨j,hj⟩
        simp only [vecMul,dotProduct,V,of_apply] at h
        simpa only [Equiv.sum_comp e,Equiv.symm_apply_apply] using
          (show (∑ i, u (e i)*(border (w (e.symm (e i)))).coeff j) =
              ∑ i, v (e i)*(border (w (e.symm (e i)))).coeff j by
            rw [e.sum_comp (fun r => u r*(border (w (e.symm r))).coeff j),
              e.sum_comp (fun r => v r*(border (w (e.symm r))).coeff j)]
            exact h)
      have hz (i : ι) : (border (w i)).coeff j = 0 :=
        (degree_lt_iff_coeff_zero _ _).mp (low_border (hw i)) j (by omega)
      simp [hz]
    funext r
    simpa using sub_eq_zero.mp (hf _ hv (e.symm r))
  have hn : V.det ≠ 0 := (V.isUnit_iff_isUnit_det.mp (vecMul_injective_iff_isUnit.mp hinj)).ne_zero
  let U := Matrix.of fun r j : Fin (d+1) => slice (w (e.symm r)) j.val
  have he : (evalRingHom (0:K)).mapMatrix U = V := by
    ext i j
    exact slice_border _ _
  change evalRingHom (0:K) U.det ≠ 0
  rw [RingHom.map_det,he]
  exact hn

theorem Table.moving (t : Table P Q B m N d M)
    (e : ι ≃ Fin (d+1)) (w : ι → Plane K)
    (hw : ∀ r, Low (w r) (d+1)) (hf : FreeBorder w) :
    ∃ A : Matrix ι ι K[X],
      (∀ r s, Read P (w r*w s*Q) B m N (A r s)) ∧
      ∃ u : K[X], u.eval 0 ≠ 0 ∧ A.det = u*(principal M (d+1)).det := by
  let V := Matrix.of fun r j : Fin (d+1) => slice (w (e.symm r)) j.val
  let D := principal M (d+1)
  refine ⟨(V*D*Vᵀ).submatrix e e,?_,V.det^2,?_,?_⟩
  · intro r s
    have h (j : Fin (d+1)) :
        Read P (y K^j.val*(w r*Q)) B m N ((V*D) (e r) j) := by
      rw [mul_left_comm,Matrix.mul_apply]
      have ht := weighted_plane (F := fun i => M (i.val+j.val)) (P := P) (Q := y K^j.val*Q)
        (B := B) (m := m) (N := N) (fun i => by
          rw [← mul_assoc,← pow_add]
          exact t _ (by omega)) (hw r)
      simpa [V,D,principal,block] using ht
    rw [mul_comm (w r),mul_assoc,submatrix_apply,Matrix.mul_apply]
    simp only [transpose_apply]
    conv_rhs => enter [2,j]; rw [mul_comm]
    simpa [V] using weighted_plane h (hw s)
  · rw [eval_pow]
    exact pow_ne_zero _ (unit_basis e w hw hf)
  rw [det_submatrix_equiv_self,det_mul,det_mul,det_transpose,pow_two]
  unfold D
  ring

end Minors
end J2
