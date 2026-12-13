module

public import J2.Approx.Weight

/-! # The first error row under translation and zoom -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2
open Residue

variable {K : Type*} [Field K] {P Q U V S T : Plane K} {m a b q k r s c : ℕ}
  {f : Polynomial K} {z : K}

theorem first_nonzero_row (hp : P ≠ 0) :
    ∃ q : ℕ, ∃ T : Plane K, P = x K^q*T ∧ border T ≠ 0 := by
  obtain ⟨d,hd,hmin⟩ := Finset.exists_min_image P.support (fun d => d 0)
    (support_nonempty.mpr hp)
  obtain ⟨T,he⟩ := x_pow_dvd hmin
  refine ⟨d 0,T,he,?_⟩
  intro h
  have hh := entry_pad T 0 (d 1) (d 0)
  rw [zero_add,← he,entry,entry,← border_coeff,h,Polynomial.coeff_zero,idx_eta] at hh
  exact mem_support_iff.mp hd hh

theorem entry_row (T : Plane K) (q j : ℕ) :
    entry (x K^q*T) q j = (border T).coeff j := by
  rw [border_coeff]
  simpa only [zero_add,entry] using entry_pad T 0 j q

theorem row_center_starts (h : border P ≠ 0) (hz : (border P).rootMultiplicity z = k) :
    Starts (center z P) k := by
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree] at hz
  exact ⟨by rw [border_center]; exact mt Polynomial.comp_X_add_C_eq_zero_iff.mp h,
    by rw [border_center,hz]⟩

/-- A nonzero error coefficient at positive X-order. -/
structure ErrorRow (P : Plane K) (q : ℕ) (f : Polynomial K) : Prop where
  pos : 0 < q
  nz : f ≠ 0
  repr : ∃ S T : Plane K, P-S^2 = x K^q*T ∧ border T = f

theorem ErrorRow.shift (h : ErrorRow P q f) (ha : 0 < a) (z : K) :
    ErrorRow (subst (x K) (shiftY a z) P) q f := by
  obtain ⟨S,T,he,ht⟩ := h.repr
  exact ⟨h.pos,h.nz,subst (x K) (shiftY a z) S,subst (x K) (shiftY a z) T,
    by rw [← map_pow,← map_sub,he,map_mul,map_pow,subst_x],(border_shear _ ha z).trans ht⟩

theorem ErrorRow.shifts (h : ErrorRow P q f) (path : Shifts r s c k P Q U V) :
    ErrorRow U q f := by
  induction path with
  | refl => exact h
  | push _ t _ _ _ ih => exact ih.shift t.ap _

theorem ErrorRow.at_center (h : ErrorRow P q f) (z : K) :
    ErrorRow (center z P) q (f.comp (Polynomial.X+Polynomial.C z)) := by
  obtain ⟨S,T,he,ht⟩ := h.repr
  exact ⟨h.pos,mt Polynomial.comp_X_add_C_eq_zero_iff.mp h.nz,center z S,center z T,
    by rw [← map_pow,← map_sub,he,map_mul,map_pow,center,subst_x],by rw [border_center,ht]⟩

theorem starts_sq (hp : Starts P (2*m)) (he : P-S^2 = x K^q*T) (hq : 0 < q) :
    Starts S m := by
  have hh := congrArg border he
  rw [map_sub,map_pow,map_mul,map_pow,border_x,zero_pow hq.ne',zero_mul,sub_eq_zero] at hh
  have hs : border S ≠ 0 := fun hn => hp.ne (by rw [hh,hn]; simp)
  have ht := hp.ord
  rw [hh,sq,Polynomial.natTrailingDegree_mul hs hs] at ht
  exact ⟨hs,by omega⟩

theorem Bound.order_row (hp : Bound (inward a b) (x K^q*T) (-((a:ℤ)*k)))
    (ht : border T ≠ 0) :
    a*k ≤ b*q+a*(border T).natTrailingDegree := by
  have he := (entry_row T q (border T).natTrailingDegree).trans_ne
    (Polynomial.coeff_natTrailingDegree_ne_zero.mpr ht)
  have hh := hp _ (mem_support_iff.mpr he)
  rw [wt_inward,idx_left,idx_right,neg_le_neg_iff] at hh
  exact_mod_cast hh

variable [CharZero K] [IsAlgClosed K]

theorem ErrorRow.weight (h : ErrorRow P q f) (hm : 0 < m) (hp : Starts P (2*m))
    (hb : Bound (inward a b) P (-((a:ℤ)*↑(2*m:ℕ)))) (ht : a*m ≤ b*q) :
    a*(2*m) ≤ b*q+a*f.natTrailingDegree := by
  obtain ⟨S,T,he,hd⟩ := h.repr
  have hh := ((starts_sq hp he h.pos).square_bound hp hm hb ⟨T,he⟩ ht h.pos).pow 2
  rw [show (↑(2:ℕ):ℤ)*-((a:ℤ)*m) = -((a:ℤ)*↑(2*m:ℕ)) by push_cast; ring] at hh
  have hu := hb.sub hh
  rw [he] at hu
  rw [← hd]
  exact Bound.order_row hu (hd.trans_ne h.nz)

theorem ErrorRow.order (h : ErrorRow P q f) (hm : 0 < m) (hp : Starts P (2*m))
    (hb : Bound (inward a b) P (-((a:ℤ)*↑(2*m:ℕ)))) (hb' : 0 < b) :
    m ≤ f.natTrailingDegree ∨ a*(2*m) ≤ b*q+a*f.natTrailingDegree := by
  rcases le_total (a*m) (b*q) with hle|hle
  · exact .inr (h.weight hm hp hb hle)
  have hw := h.weight hm hp (Residue.weaken (u := q) (v := m) hb hb' (by
    rw [mul_comm q,mul_comm m]; exact hle)) (mul_comm _ _).le
  rw [two_mul,mul_add,mul_comm m q] at hw
  exact .inl (Nat.le_of_mul_le_mul_left (by omega : q*m ≤ q*f.natTrailingDegree) h.pos)

end J2
