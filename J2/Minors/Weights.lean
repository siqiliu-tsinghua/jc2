module

public import J2.Minors.Translate
public import J2.Minors.Leading

/-! # Hankel determinants with polynomial row and column weights -/

@[expose] public section
noncomputable section
namespace J2.Minors
open Polynomial Matrix Residue Hankel

variable {K : Type*} [Field K] {P Q B D : Plane K}
  {h i j m N d k l E F a b n : ℕ} {c : ℤ} {z : K}
  {I J U V : Fin h → ℕ} {M L : ℕ → K[X]}

private theorem weighted {f : K[X]} {F : Fin (d+1) → K[X]}
    (t : ∀ i, Read P (y K^(i:Fin (d+1)).val*Q) B m N (F i))
    (hf : f.natDegree ≤ d) :
    Read P (vertical f*Q) B m N (∑ i, C (f.coeff i.val)*F i) := by
  have he : vertical f*Q = ∑ i : Fin (d+1),
      MvPolynomial.C (f.coeff i.val)*(y K^i.val*Q) := by
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hf)]
    rw [Fin.sum_univ_eq_sum_range (fun i => MvPolynomial.C (f.coeff i)*(y K^i*Q))]
    simp only [map_sum,Finset.sum_mul,map_mul,vertical_C,map_pow,vertical_X,mul_assoc]
  rw [he]
  suffices ∀ s : Finset (Fin (d+1)),
      Read P (∑ i ∈ s, MvPolynomial.C (f.coeff i.val)*(y K^i.val*Q)) B m N
        (∑ i ∈ s, C (f.coeff i.val)*F i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (t 0).scale 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact ((t i).scale _).add ih

def principal (M : ℕ → K[X]) (h : ℕ) := block M (Fin.val : Fin h → ℕ) Fin.val

/-- Reading the same bilinear form in polynomial coordinates multiplies
the determinant by a constant. No independence hypothesis is needed. -/
theorem Table.change_scale {ι : Type*} [Fintype ι] [DecidableEq ι] (t : Table P Q B m N d M)
    (e : ι ≃ Fin (d+1)) (W : ι → K[X]) (hW : ∀ r, (W r).natDegree ≤ d) :
    ∃ A : Matrix ι ι K[X],
      (∀ r s, Read P (vertical (W r)*vertical (W s)*Q) B m N (A r s)) ∧
      ∃ c : K, ∀ i, A.det.coeff i = c * (principal M (d+1)).det.coeff i := by
  let U : Matrix (Fin (d+1)) (Fin (d+1)) K :=
    .of fun r s => (W (e.symm r)).coeff s.val
  let V := (C : K →+* K[X]).mapMatrix U
  let D := principal M (d+1)
  refine ⟨(V*D*Vᵀ).submatrix e e,?_,?_⟩
  · intro r s
    have hw (j : Fin (d+1)) :
        Read P (y K^j.val*(vertical (W r)*Q)) B m N ((V*D) (e r) j) := by
      rw [mul_left_comm,Matrix.mul_apply]
      have ht := weighted (F := fun i => M (i.val+j.val)) (P := P) (Q := y K^j.val*Q)
        (B := B) (m := m) (N := N) (fun i => by
          rw [← mul_assoc,← pow_add]
          exact t _ (by omega)) (hW r)
      simpa [V,U,D,principal,block] using ht
    rw [mul_comm (vertical (W r)),mul_assoc,submatrix_apply,Matrix.mul_apply]
    simp only [transpose_apply]
    conv_rhs => enter [2,j]; rw [mul_comm]
    simpa [V,U] using weighted hw (hW s)
  refine ⟨U.det*U.det,fun i => ?_⟩
  rw [det_submatrix_equiv_self,det_mul,det_mul,det_transpose,show V.det = C U.det
    from (RingHom.map_det _ _).symm,mul_comm _ (C U.det),coeff_C_mul,coeff_C_mul]
  exact (mul_assoc ..).symm

theorem Table.change {ι : Type*} [Fintype ι] [DecidableEq ι] (t : Table P Q B m N d M)
    (e : ι ≃ Fin (d+1)) (W : ι → K[X]) (hW : ∀ r, (W r).natDegree ≤ d) :
    ∃ A : Matrix ι ι K[X],
      (∀ r s, Read P (vertical (W r)*vertical (W s)*Q) B m N (A r s)) ∧
      ∀ i, (principal M (d+1)).det.coeff i = 0 → A.det.coeff i = 0 := by
  obtain ⟨A,ha,c,hc⟩ := t.change_scale e W hW
  exact ⟨A,ha,fun i hi => by rw [hc,hi,mul_zero]⟩

/-- A fixed nonzero leading coefficient after expansion and constant scaling
determines the exact order of the original polynomial. -/
theorem At.order_of_scale {f g : K[X]} {v a : K} (hb : 0 < b)
    (h : At (i*b) (expand K b f) v) (hv : v ≠ 0)
    (hc : ∀ k, f.coeff k = a*g.coeff k) :
    X^i ∣ g ∧ g.coeff i ≠ 0 := by
  have hn := h.coeff.trans_ne hv
  rw [coeff_expand_mul hb,hc] at hn
  refine ⟨X_pow_dvd_iff.mpr ?_,right_ne_zero_of_mul hn⟩
  intro k hk
  have he := (h.smaller (Nat.mul_lt_mul_of_pos_right hk hb)).coeff
  rw [coeff_expand_mul hb,hc] at he
  exact (mul_eq_zero.mp he).resolve_left (left_ne_zero_of_mul hn)

/-- Read a principal determinant from the leading entries in a polynomial basis.
Keeping the size equality explicit avoids reducing a concrete determinant when
passing from the degree bound of the basis to the size of the minor. -/
theorem Table.order_of_entries {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι K} {r s : ι → ℕ}
    (t : Table P Q B m N d M) (e : ι ≃ Fin (d+1)) (W : ι → K[X])
    (hW : ∀ x, (W x).natDegree ≤ d) (hj : d+1 = j) (hb : 0 < b)
    (hg : G.det ≠ 0) (hs : (∑ x, r x) + (∑ y, s y) = i*b)
    (hw : ∀ x y, ∀ {g : K[X]}, Read P (vertical (W x)*vertical (W y)*Q) B m N g →
      At (r x+s y) (expand K b g) (G x y)) :
    X^i ∣ (principal M j).det ∧ (principal M j).det.coeff i ≠ 0 := by
  obtain ⟨A,ha,a,hd⟩ := t.change_scale e W hW
  have H := At.det (r := r) (s := s) (G := G) (A := (expand K b).toRingHom.mapMatrix A)
    (fun x y => hw x y (ha x y))
  rw [hs,← RingHom.map_det] at H
  rw [hj] at hd
  exact At.order_of_scale hb H hg hd

end J2.Minors
