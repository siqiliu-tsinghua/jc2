module

public import J2.CommonRow.Descendants

/-! # Restricting the index of an intermediate side by the actual inner crossing -/

@[expose] public section
noncomputable section
namespace J2.CommonRow
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {f : K[X]}
    {z α β : K} {g M B r s u v a d e k D n i : ℕ}


open Cluster

omit [CharZero K] [IsAlgClosed K] in
theorem Column.chart_at (h : Column r s D ((r+s)*D-e) P Q f)
    (hr : 1 < r) (hs : r < s) (hc : r.Coprime s) (hn : e ≤ (r+s)*D)
    (hz : f.rootMultiplicity z = k) (hk : D < e*k) :
    Chart (center z P) (center z Q) r s D e k := by
  obtain ⟨p,hp,h₁⟩ := h.first
  obtain ⟨q,hq,h₂⟩ := h.second
  obtain ⟨J,hJ,h₃⟩ := h.source
  have start {U : Plane K} {t : ℕ} {a : K} (ha : a ≠ 0) (he : border U = C a*f^t) :
      Starts (center z U) (t*k) := by
    have hh := mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero t h.ne)
    exact row_center_starts (he.trans_ne hh) (by
      rw [he,rootMultiplicity_mul hh,rootMultiplicity_C,zero_add,order_pow h.ne,hz])
  refine ⟨hr,hs,hc,h.dp,hk,hn,start hp h₁,start hq h₂,J,hJ,?_⟩
  rw [center,localJac_subst_y,h₃]
  simp [y]

theorem Index.on_column (hi : Index r s D ((r+s)*D-e) P Q f i)
    (h : Column r s D ((r+s)*D-e) P Q f)
    (hr : 1 < r) (hs : r < s) (hc : r.Coprime s) (hn : e ≤ (r+s)*D)
    {l : List ℕ} (hl : ∀ k ∈ l, ∃ z : K, f.rootMultiplicity z = k) (depth : ℕ) :
    i ∈ candidates depth r s D e l := by
  obtain ⟨α,hα,hp⟩ := h.first
  have hb := hi.bound
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩
  rw [Bool.and_eq_true]
  refine ⟨decide_eq_true ⟨hi.pos,?_⟩,List.all_eq_true.mpr ?_⟩
  · rcases hb.eq_or_lt with he|ht
    · exact .inl he
    refine .inr ⟨hi.primitive ht,GD.dvd_common (dvd_mul_right _ _) ?_⟩
    intro j hj
    obtain ⟨w,hw⟩ := hl j hj
    rw [mul_comm,← hw]
    exact hi.dvd ht w
  intro k hk
  obtain ⟨w,hw⟩ := hl k hk
  rw [Bool.or_eq_true]
  rcases le_or_gt (e*k) D with ha|ha
  · exact .inl (decide_eq_true ha)
  have hp := Cluster.index (D := D) h.ne (Nat.zero_lt_of_lt hr) hα w
    (P := center w P) (by rw [border_center,hp,mul_comp,C_comp,pow_comp]) hl
  exact .inr (hi.admissible hw (h.chart_at hr hs hc hn hw ha) hp depth)

theorem Index.link
    (hi : Index r s D n (MvPolynomial.C α*columnAt v (r*D) P)
      (MvPolynomial.C β*columnAt v (s*D) Q) f i)
    (h : Branch P Q H z g r s M B u 1 d e k)
    (hp : Bound (mixed v 1) P ↑(r*D:ℕ)) (hq : Bound (mixed v 1) Q ↑(s*D:ℕ))
    (ha : α ≠ 0) (hb : β ≠ 0) (hz : f.rootMultiplicity 0 = B)
    (hv : v = u+a) (hd : D = d+a*B) (hr : D*((r+s)*d-e) < n*d) (depth : ℕ) :
    ∃ j ∈ candidates depth r s d e [k], i*d = D*j := by
  obtain ⟨hp',hu⟩ := adjacent hp (by simpa only [Nat.cast_one] using h.leading_left.bound) hv hd α
  obtain ⟨hq',hv'⟩ := adjacent hq (by simpa only [Nat.cast_one] using h.leading_right.bound) hv hd β
  have hh := original h ha hb
  rw [← hu,← hv'] at hh
  have h₀ : center (0:K) = AlgHom.id K (Plane K) := by ext j; fin_cases j <;> simp [center]
  obtain ⟨_,j,he,hj⟩ := hi.descend (a := a) (b := 1) (c := 1) hz
    (by rw [h₀]; exact .refl) (by decide) (by rw [one_mul,hd,add_comm]) hr hp' hq' hh h.col_degree
  rw [hu,hv'] at hj
  refine ⟨j,hj.on_column (original h ha hb) h.chart.left h.chart.right h.chart.coprime
    h.chart.bound ?_ depth,he⟩
  intro l hl
  rw [List.mem_singleton] at hl
  exact ⟨z^u,h.col_order.trans hl.symm⟩

end J2.CommonRow
