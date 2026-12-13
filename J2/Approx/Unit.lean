module

public import J2.Approx.Terminal
public import J2.Univariate.Valuation

/-! # Orders at a light point with an extra polynomial multiplier -/

@[expose] public section
noncomputable section
namespace J2.PowerRow
open Residue Polynomial

variable {K : Type*} [Field K] {P Q U V W : Plane K} {m a b q k r s c l n : ℕ}
  {f : Polynomial K} {z : K}

theorem with_multiplier (h : PowerRow n (W*P) q f) (path : Shifts r s c k P Q U V) :
    ∃ W', border W' = border W ∧ PowerRow n (W'*U) q f := by
  induction path with
  | refl => exact ⟨W,rfl,h⟩
  | push _ t _ _ _ ih =>
    obtain ⟨T,ht,h'⟩ := ih
    exact ⟨_,(border_shear T t.ap _).trans ht,by simpa only [map_mul] using h'.shift t.ap _⟩

variable [CharZero K] [IsAlgClosed K]

theorem order_zero (h : PowerRow n P q f) (hn : 1 < n) (hm : 0 < m)
    (hp : Starts P (n*m)) (hb : Bound (inward a b) P (-((a:ℤ)*↑(n*m:ℕ)))) (hb' : 0 < b) :
    (n-1)*m ≤ f.natTrailingDegree ∨ a*(n*m) ≤ b*q+a*f.natTrailingDegree := by
  have hc : center (0:K) = AlgHom.id K (Plane K) := by
    ext i; fin_cases i <;> simp [center]
  have hv : Shifts 1 1 1 1 (center 0 P) P P P := by rw [hc]; exact .refl
  rw [← row_order_zero]
  exact h.order hn hm hv hp hb hb'

theorem order_unit (h : PowerRow n (W*P) q f) (hn : 1 < n) (hm : 0 < m)
    (path : Shifts r s c l (center z P) Q U V) (hp : Starts U (n*m))
    (hb : Bound (inward a b) U (-((a:ℤ)*↑(n*m:ℕ)))) (hb' : 0 < b)
    (hw : (border W).eval z ≠ 0) :
    (n-1)*m ≤ f.rootMultiplicity z ∨ a*(n*m) ≤ b*q+a*f.rootMultiplicity z := by
  have ht := h.at_center z
  rw [map_mul] at ht
  obtain ⟨T,hT,h'⟩ := ht.with_multiplier path
  have ht' : (border T).eval 0 ≠ 0 := by
    rw [hT,border_center,eval_comp,eval_add,eval_X,eval_C,zero_add]; exact hw
  have hs : Starts T 0 := ⟨fun hz => ht' (by rw [hz,eval_zero]),xt_zero ht'⟩
  have hh := hs.mul hp
  rw [zero_add] at hh
  rw [rootMultiplicity_eq_natTrailingDegree]
  exact h'.order_zero hn hm hh (((nonpos T a b).mul hb).mono (by simp)) hb'

end J2.PowerRow
