module

public import J2.CommonRow.Index
public import J2.Path.Column
public import J2.Poles.SideFace

/-! # Transport from an integral intermediate face to the original crossing -/

@[expose] public section
noncomputable section
namespace J2.CommonRow
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {f : K[X]}
    {z α β : K} {g M B r s u v a d e k D n i : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem adjacent (hp : Bound (mixed v 1) P ↑(r*D:ℕ))
    (hu : Bound (mixed u 1) P ↑(r*d:ℕ))
    (hv : v = u+a) (hd : D = d+a*B) (α : K) :
    Bound (inward a 1) (MvPolynomial.C α*columnAt v (r*D) P) (-((a:ℤ)*↑(r*B:ℕ))) ∧
    focus a 1 (r*B) (MvPolynomial.C α*columnAt v (r*D) P) =
      MvPolynomial.C α*columnAt u (r*d) P := by
  obtain ⟨h₁,h₂⟩ := hp.column_between (k := r*B) hu hv (by rw [hd]; push_cast; ring)
  refine ⟨h₁.C_mul α,?_⟩
  rw [focus,Nat.cast_one,reindex_C_mul,h₂]

omit [IsAlgClosed K] in
theorem original (h : Branch P Q H z g r s M B u 1 d e k) (ha : α ≠ 0) (hb : β ≠ 0) :
    Column r s d ((r+s)*d-e) (MvPolynomial.C α*columnAt u (r*d) P)
      (MvPolynomial.C β*columnAt u (s*d) Q) (col H) := by
  obtain ⟨p,q,hp,hq,h₁,h₂⟩ := h.powers
  have hu := h.leading_left.bound
  have hv := h.leading_right.bound
  rw [Nat.cast_one] at hu hv h₁ h₂
  have hs := h.edge.slope
  have he := h.edge.sum
  have hl := h.chart.bound
  have hk : k < B := by
    have hh := h.edge.multiple
    have hw := h.edge.weight
    have hd := h.edge.lower
    rw [one_mul] at hw
    exact lt_of_mul_lt_mul_left (by omega : u*k < u*B) (Nat.zero_le u)
  refine ⟨h.chart.rp,h.chart.dp,Nat.sub_lt (h.chart.cp.trans_le hl) h.chart.cp,h.col_ne,
    ⟨z^u,by rw [h.col_order]; exact h.chart.kp,by rwa [h.col_order,h.col_degree]⟩,
    ⟨α*p,mul_ne_zero ha hp,?_⟩,⟨β*q,mul_ne_zero hb hq,?_⟩,?_⟩
  · rw [map_mul,border_C,columnAt,hu.border_reindex,h₁]
    change _*col _ = _
    rw [map_mul,col_C,map_pow,← mul_assoc,← map_mul]
  · rw [map_mul,border_C,columnAt,hv.border_reindex,h₂]
    change _*col _ = _
    rw [map_mul,col_C,map_pow,← mul_assoc,← map_mul]
  obtain ⟨J,hJ,hj⟩ := h.minimal.keller
  refine ⟨α*β*(-J),mul_ne_zero (mul_ne_zero ha hb) (neg_ne_zero.mpr hJ),?_⟩
  rw [columnAt,columnAt,localJac_scale,column_source hu hv hj,Int.cast_one,
    neg_one_mul,show (u:ℤ)-1 = e by omega,← Nat.cast_add,← add_mul,← Nat.cast_sub hl,
    Int.toNat_natCast,← mul_assoc,← map_mul]

/-- Read the original crossing on the zero branch of the next integral face. -/
theorem Index.crossing
    (hi : Index r s D n (MvPolynomial.C α*columnAt v (r*D) P)
      (MvPolynomial.C β*columnAt v (s*D) Q) f i)
    (h : Branch P Q H z g r s M B u 1 d e k)
    (hp : Bound (mixed v 1) P ↑(r*D:ℕ)) (hq : Bound (mixed v 1) Q ↑(s*D:ℕ))
    (ha : α ≠ 0) (hb : β ≠ 0) (hz : f.rootMultiplicity 0 = B)
    (hv : v = u+a) (hd : D = d+a*B) (hr : D*((r+s)*d-e) < n*d) (hc : d.Coprime k) :
    i*d = D*((r+s)*d-e) := by
  obtain ⟨hp',hu⟩ := adjacent hp (by simpa only [Nat.cast_one] using h.leading_left.bound) hv hd α
  obtain ⟨hq',hv'⟩ := adjacent hq (by simpa only [Nat.cast_one] using h.leading_right.bound) hv hd β
  have hh := original h ha hb
  rw [← hu,← hv'] at hh
  have h₀ : center (0:K) = AlgHom.id K (Plane K) := by ext j; fin_cases j <;> simp [center]
  obtain ⟨_,j,he,hj⟩ := hi.descend (a := a) (b := 1) (c := 1) hz
    (by rw [h₀]; exact .refl) (by decide) (by rw [one_mul,hd,add_comm]) hr hp' hq' hh h.col_degree
  rwa [hj.last (z := z^u) (by rwa [h.col_order])] at he

end J2.CommonRow
