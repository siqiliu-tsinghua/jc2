module

public import J2.Local.Reflect
public import J2.Residue.Zoom

/-!
# Inverting a regular center to finite order

For an arc through a nonzero center the projective coordinate change
only needs an inverse modulo terms of the required weight.
-/

@[expose] public section
noncomputable section
namespace J2.Light
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q U W I : Plane K} {β : K} {a n m e : ℕ}

def Deep (a n : ℕ) (P : Plane K) := Bound (inward a 1) P (-(n:ℤ))

theorem zero (P : Plane K) (a : ℕ) : Deep a 0 P := by
  simpa [Deep] using nonpos P a 1

namespace Deep

theorem mono (h : Deep a n P) (hl : m ≤ n) : Deep a m P :=
  Bound.mono h (by omega)

theorem add (h : Deep a n P) (g : Deep a n Q) : Deep a n (P+Q) := Bound.add h g

theorem sub (h : Deep a n P) (g : Deep a n Q) : Deep a n (P-Q) := Bound.sub h g

theorem mul (h : Deep a n P) (g : Deep a m Q) : Deep a (n+m) (P*Q) :=
  (Bound.mul h g).mono (by omega)

theorem pow (h : Deep a n P) (m : ℕ) : Deep a (m*n) (P^m) :=
  (Bound.pow h m).mono (by rw [Nat.cast_mul,mul_neg])

theorem dvd (h : Deep a n P) (hd : P ∣ Q) : Deep a n Q := by
  obtain ⟨U,rfl⟩ := hd
  exact h.mul (zero _ _)

theorem coeff (h : Deep a n P) {i : ℕ} (hi : a*i < n) : (border P).coeff i = 0 := by
  rw [border_coeff]
  by_contra hn
  have := h _ (mem_support_iff.mpr hn)
  rw [wt_inward,idx_left,idx_right,← Nat.cast_mul] at this
  omega

end Deep

theorem x_deep (a : ℕ) : Deep a 1 (x K) := bound_x K (inward a 1)

open Polynomial in
theorem positive (ha : 0 < a) (hp : (border P).eval 0 = 0) : Deep a 1 P := by
  intro m hm
  have hx : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
    by_contra! he
    apply mem_support_iff.mp hm
    rw [← idx_eta m,he.1,he.2,← border_coeff,coeff_zero_eq_eval_zero,hp]
  rw [wt_inward]
  have ht := Nat.le_mul_of_pos_left (m 1) ha
  rw [← Nat.cast_mul a (m 1)]
  omega

theorem inverse_to (ha : 0 < a) (hb : β ≠ 0) (hw : (border W).eval 0 = β) (n : ℕ) :
    ∃ I : Plane K, Deep a n (1-W*I) := by
  have hi : Deep a 1 (1-W*C β⁻¹) := positive ha (by simp [hw,hb])
  induction n with
  | zero => exact ⟨0,zero _ _⟩
  | succ n ih =>
    obtain ⟨I,hI⟩ := ih
    refine ⟨I+(1-W*I)*C β⁻¹,?_⟩
    rw [show 1-W*(I+(1-W*I)*C β⁻¹) = (1-W*I)*(1-W*C β⁻¹) by ring]
    exact hI.mul hi

open Polynomial in
theorem inverse_border (hb : β ≠ 0) (hw : border W = Polynomial.X+Polynomial.C β)
    (hi : Deep a n (1-W*I)) (hn : a < n) :
    (border I).eval 0 = β⁻¹ ∧ (derivative (border I)).eval 0 ≠ 0 := by
  have h₀ := hi.coeff (i := 0) (by omega)
  have h₁ := hi.coeff (i := 1) (by omega)
  rw [map_sub,map_one (border (K := K)),map_mul,hw,coeff_zero_eq_eval_zero] at h₀
  simp only [Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,zero_add] at h₀
  have he : (border I).eval 0 = β⁻¹ := by
    apply mul_left_cancel₀ hb
    rw [mul_inv_cancel₀ hb]; exact (sub_eq_zero.mp h₀).symm
  refine ⟨he,?_⟩
  rw [map_sub,map_one (border (K := K)),map_mul,hw,add_mul,Polynomial.coeff_sub,Polynomial.coeff_one,Polynomial.coeff_add,Polynomial.coeff_X_mul,
    Polynomial.coeff_C_mul,coeff_zero_eq_eval_zero,he] at h₁
  rw [← coeff_zero_eq_eval_zero,coeff_derivative]
  intro hh
  simp at hh
  simp [hh,hb] at h₁

def chart (I : Plane K) := subst (x K*I) I

theorem pull (hp : Bound ordinary P e) (hi : Deep a n (1-W*I))
    (hv : Deep a n (subst (x K) W P)) : Deep a n (chart I (turn e P)) := by
  suffices hh : Deep a n (chart I (turn e P)-I^e*subst (x K) W P) by
    simpa using hh.add (hv.dvd (dvd_mul_left _ (I^e)))
  rw [P.as_sum,map_sum,map_sum,map_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply bound_sum
  intro d hd
  have ht := hp d hd
  rw [wt_ordinary,degree_pair] at ht
  rw [turn_monomial,monomial_pair,monomial_pair,idx_left,idx_right,wt_ordinary,degree_pair,
    chart,map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y,
    map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y]
  have he : d 0+(↑e-(↑(d 0+d 1:ℕ):ℤ)).toNat+d 1 = e := by omega
  apply hi.dvd
  have h₁ := sub_dvd_pow_sub_pow (1:Plane K) (W*I) (d 1)
  rw [one_pow] at h₁
  have h₂ := dvd_mul_of_dvd_right h₁ (C (P.coeff d)*(x K*I)^d 0*I^(↑e-(↑(d 0+d 1:ℕ):ℤ)).toNat)
  convert h₂ using 1
  rw [mul_pow,mul_pow,show I^e = I^d 0*I^(↑e-(↑(d 0+d 1:ℕ):ℤ)).toNat*I^d 1 by
    rw [← pow_add,← pow_add,he]]
  ring

end J2.Light
