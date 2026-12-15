module

public import J2.CommonRow.Global
public import J2.Path.UniqueCenter

/-! # Transport of the common index all the way to the horizontal row -/

@[expose] public section
noncomputable section
namespace J2.CommonRow
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] {P Q H T : Plane K} {f : K[X]}
    {z α β : K} {g M A B r s u v a d e k D n i j : ℕ}

/-- In the chart at infinity we keep the exponent of X, while in the
integral mixed chart we keep that of Y. -/
theorem horizontal (h : Horizontal P Q T r s A B)
    (ha : α ≠ 0) (hb : β ≠ 0) (hz : 0 < (row T).rootMultiplicity z)
    (hl : (row T).rootMultiplicity z < A) :
    Column r s B ((r+s)*B-1)
      (MvPolynomial.C α*reindex (axis 1) ↑(r*B:ℕ) 0 P)
      (MvPolynomial.C β*reindex (axis 1) ↑(s*B:ℕ) 0 Q) (row T) := by
  obtain ⟨p,q,hp,hq,h₁,h₂⟩ := h.powers
  have hu := (h.minimal.horizontal h.left).bound
  have hv := (h.minimal.horizontal_right h.right).bound
  have hn : 0 < (r+s)*B := Nat.mul_pos (Nat.add_pos_left h.data.left_pos _) h.pos
  refine ⟨h.data.left_pos,h.pos,Nat.sub_lt hn one_pos,h.ne,
    ⟨z,hz,by rwa [h.degree]⟩,
    ⟨α*p,mul_ne_zero ha hp,?_⟩,⟨β*q,mul_ne_zero hb hq,?_⟩,?_⟩
  · unfold stripe at h₁
    rw [map_mul,border_C,hu.border_reindex,h₁]
    change _*row _ = _
    rw [map_mul,row_C,map_pow,← mul_assoc,← map_mul]
  · unfold stripe at h₂
    rw [map_mul,border_C,hv.border_reindex,h₂]
    change _*row _ = _
    rw [map_mul,row_C,map_pow,← mul_assoc,← map_mul]
  obtain ⟨J,hJ,hj⟩ := h.minimal.keller
  have hx : axis 1 = mixed 1 0 := by
    ext l
    fin_cases l <;> simp [axis,mixed,blend]
  rw [hx] at hu hv ⊢
  refine ⟨α*β*(-J),mul_ne_zero (mul_ne_zero ha hb) (neg_ne_zero.mpr hJ),?_⟩
  rw [localJac_scale,initial_source hu hv hj,Int.cast_one,neg_one_mul,sub_zero,
    ← Nat.cast_add,← add_mul,← Nat.cast_one,← Nat.cast_sub hn,Int.toNat_natCast,← mul_assoc,← map_mul]

variable [IsAlgClosed K]

/-- Each multiplicity on the horizontal row constrains the index at
the adjoining integral crossing, including roots outside the chosen chart. -/
theorem Index.horizontal_dvd
    (hi : Index r s d n (MvPolynomial.C α*columnAt u (r*d) P)
      (MvPolynomial.C β*columnAt u (s*d) Q) f j)
    (h : Horizontal P Q T r s A B) (hc : Centered P Q r s A B M)
    (hp : Bound (mixed u 1) P ↑(r*d:ℕ)) (hq : Bound (mixed u 1) Q ↑(s*d:ℕ))
    (ha : α ≠ 0) (hb : β ≠ 0) (hg : M < A) (hw : M+d = u*B)
    (hd : f.natDegree = B) (hr : B*n < ((r+s)*B-1)*d)
    (z : K) : d ∣ j*(row T).rootMultiplicity z := by
  have hz := h.order_zero hc
  have hh := horizontal h ha hb (z := 0) (by rw [hz]; exact h.pos.trans hc.heavy)
    (by rwa [hz])
  obtain ⟨F,L,hF,hv,hl⟩ := hi.witness
  obtain ⟨i,G,he⟩ := hh.exists_first hF
  have ho := hh.law hF he
  obtain ⟨ha',hf⟩ := hF.global ((h.minimal.horizontal h.left).bound.C_mul α)
    ((h.minimal.horizontal_right h.right).bound.C_mul β) 0
  obtain ⟨hb',hf'⟩ := hF.global (hp.C_mul α) (hq.C_mul β) 1
  rw [reindex_C_mul,reindex_C_mul] at hf hf'
  rw [← hf] at he
  unfold columnAt at hv
  rw [← hf'] at hv
  obtain ⟨h₁,h₂⟩ := compare_axes ha' hb' he hv
  have hm := hl.degree
  rw [hd] at hm
  obtain ⟨hlt,hij⟩ := compare_global (by ring) hw h₁ h₂ hr hi.bound
    (fun hi => by simpa only [hz] using ho.orders hi 0) hm
  have ht := (Nat.dvd_add_right (dvd_mul_right B _)).mp
    ((ho.orders hlt z).symm ▸ dvd_mul_of_dvd_left (dvd_mul_left B (r*s)) _)
  obtain ⟨k,hk⟩ := ht
  refine ⟨k,Nat.eq_of_mul_eq_mul_left h.pos ?_⟩
  rw [← mul_assoc,← hij,mul_right_comm,hk]
  ring

end J2.CommonRow
