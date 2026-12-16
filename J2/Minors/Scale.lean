module

public import J2.Minors.Translate

/-! # Spacing of distinct powers and scaling of a residue determinant -/

@[expose] public section
noncomputable section
namespace J2.Minors
open Polynomial Matrix Residue Hankel

variable {K : Type*} [Field K] {P Q B D : Plane K}
  {h i j m N d k l E F a b n : ℕ} {c : ℤ} {z : K}
  {I J U V : Fin h → ℕ} {M L : ℕ → K[X]}

private theorem indices (hI : Function.Injective I) :
    h*h ≤ h+2*∑ r, I r := by
  let f (r s : Fin h) := if I s < I r then 1 else 0
  have e (r s : Fin h) : 1 = (if s = r then 1 else 0) + f r s + f s r := by
    by_cases hs : s = r
    · simp [f,hs]
    have hn := hI.ne hs
    rcases hn.lt_or_gt with h|h <;> simp [f,h,hs,h.not_gt]
  have hb (r : Fin h) : ∑ s, f r s ≤ I r := by
    simp only [f,Finset.sum_boole]
    simpa using Finset.card_le_card_of_injOn
      (s := Finset.univ.filter (fun s => I s < I r)) (t := Finset.range (I r))
      I (fun s hs => Finset.mem_range.mpr (Finset.mem_filter.mp hs).2) hI.injOn
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl fun r _ =>
    Finset.sum_congr (s₁ := Finset.univ) rfl fun s _ => e r s
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at he
  have hp : (∑ r, ∑ s, f s r) = ∑ r, ∑ s, f r s := Finset.sum_comm
  have := Finset.sum_le_sum (s := Finset.univ) (fun r _ => hb r)
  omega

private theorem distinct (ha : (block M I J).det.coeff i ≠ 0) : Function.Injective I := by
  intro r s hrs
  by_contra hn
  have e : block M I J r = block M I J s := by funext j; simp [block,hrs]
  exact ha (by rw [det_zero_of_row_eq hn e,coeff_zero])

theorem gaps (ha : (block M I J).det.coeff i ≠ 0) :
    h*h ≤ h+(∑ r, I r)+(∑ s, J s) := by
  have hu := indices (distinct ha)
  have e : (block M I J)ᵀ = block M J I := by ext r s : 2; simp [block,add_comm]
  rw [← det_transpose,e] at ha
  have hv := indices (distinct ha)
  omega

/-- Exact removal of a common factor and row and column powers. -/
theorem scale_det {A G : Matrix (Fin h) (Fin h) K[X]}
    (hs : ∀ r s, X^n*A r s = X^(a*(I r+J s))*G r s) :
    X^(h*n)*A.det = X^(a*((∑ r, I r)+(∑ s, J s)))*G.det := by
  let W := Matrix.of fun r s => X^(a*J s)*G r s
  have e : (X^n : K[X]) • A = Matrix.of fun r s => X^(a*I r)*W r s := by
    ext r s : 2
    rw [Matrix.smul_apply,smul_eq_mul,hs,mul_add,pow_add,mul_assoc]
    rfl
  have eq := congrArg Matrix.det e
  rw [Matrix.det_smul,Fintype.card_fin,← pow_mul,mul_comm n,det_mul_column,
    show W = Matrix.of (fun r s => X^(a*J s)*G r s) from rfl,
    det_mul_row,Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum,
    ← Finset.mul_sum,← Finset.mul_sum,← mul_assoc,← pow_add,← mul_add] at eq
  exact eq

theorem index {f g : K[X]} (hb : 0 < b)
    (hd : X^n*expand K b f = X^k*g) (hn : f.coeff i ≠ 0) :
    ∃ j, b*i+n = j+k ∧ g.coeff j ≠ 0 := by
  have he : (X^k*g).coeff (b*i+n) ≠ 0 := by
    rw [← hd,coeff_X_pow_mul,mul_comm b,coeff_expand_mul hb]
    exact hn
  have ht : k ≤ b*i+n := le_of_not_gt fun h =>
    he (X_pow_dvd_iff.mp (dvd_mul_right (X^k) g) _ h)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le' ht
  rw [hj,coeff_X_pow_mul] at he
  exact ⟨j,hj,he⟩

theorem Table.zoom (t : Table P Q B m N d M) (hm : 0 < m)
    (he : border B = X^m) (ha : 0 < a) (hb : 0 < b)
    (hw : Bound (inward a b) P (-((a:ℤ)*m))) (hl : a*m+(2*d*a+n) ≤ b*N) :
    ∃ L, Table (reindex (inward a b) (-((a:ℤ)*m)) 1 P) (Residue.zoom a b Q)
      (reindex (inward a b) (-((a:ℤ)*m)) 1 B) m n d L ∧
      ∀ j ≤ 2*d, X^(a*(m-1))*expand K b (M j) = X^(a*j)*L j := by
  have h (j) (hj : j ≤ 2*d) :
      ∃ g, Read (reindex (inward a b) (-((a:ℤ)*m)) 1 P)
        (y K^j*Residue.zoom a b Q) (reindex (inward a b) (-((a:ℤ)*m)) 1 B) m n g ∧
        X^(a*(m-1))*expand K b (M j) = X^(a*j)*g := by
    obtain ⟨R,tr,hr⟩ := t j hj
    have hja : a*j ≤ 2*d*a := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hj
    have s := tr.zoom hm he ha hb hw (l := a*j+n) (by omega)
    rw [map_mul,map_pow,show Residue.zoom a b (y K) = x K^a*y K from subst_y ..,
      mul_pow,← pow_mul,mul_assoc] at s
    obtain ⟨U,u,hu⟩ := s.unpad
    refine ⟨_,⟨_,u,rfl⟩,?_⟩
    rw [← hr,← slice_zoom,hu,slice_x_pow_mul]
  choose! L hL using h
  exact ⟨L,fun j hj => (hL j hj).1,fun j hj => (hL j hj).2⟩

theorem moved (hs : ∀ j ≤ 2*d, X^n*expand K b (M j) = X^(a*j)*L j)
    (hI : ∀ r, I r ≤ d) (hJ : ∀ s, J s ≤ d) (hb : 0 < b)
    (ha : (block M I J).det.coeff i ≠ 0) :
    ∃ j, b*i+h*n = j+a*((∑ r, I r)+(∑ s, J s)) ∧ (block L I J).det.coeff j ≠ 0 := by
  apply index hb _ ha
  change X^(h*n)*(expand K b).toRingHom (block M I J).det = _
  rw [RingHom.map_det]
  exact scale_det (I := I) (J := J) fun r s =>
    hs (I r+J s) (by specialize hI r; specialize hJ s; omega)

end J2.Minors
