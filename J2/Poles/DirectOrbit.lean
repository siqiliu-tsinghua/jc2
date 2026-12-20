module

public import J2.Poles.DirectCover
public import J2.GD.TerminalValue
public import J2.GD.Jet.Quadratic
public import J2.Cover.Single

/-! # Nonzero first coefficients and a single orbit of heavy roots -/

@[expose] public section
noncomputable section
namespace J2.Poles.Direct
open Polynomial Residue Poles

variable {K : Type*} [Field K]
    {P Q R U V G : Plane K} {f g A B W : K[X]} {z v J u y₀ : K}
    {r s D c k γ H a b d m n N i j t l : ℕ}

open scoped Classical
open GD

variable [CharZero K]

theorem Point.vanish {q j₀ a₀ : ℕ} (h : Point r s k b d m n u J 0) (hj : J ≠ 0)
    (hb : 0 < b) (hd : 0 < d) (hr : 0 < r) (hk : 0 < k)
    (hm : 0 < m) (ha : 0 < a₀) (ht : a₀ < q) (he : b*q+1 = r*k+s*k)
    (hp : s*n = r*m+j₀) (hi : m*(r*k)+b*a₀ = 0+n*(s*k)+1) :
    ∃ A B f g L : K[X], EndForm r s k b A B u ((b:K)*J/d) ∧
      Terminal r s k b q A B f g u ((b:K)*J/d) ∧ Jet j₀ r (a₀+1) f L ∧ L.coeff a₀ = 0 := by
  obtain ⟨A,B,R,h,hd',hv,hdiv⟩ := h
  obtain ⟨f,g,H⟩ := h.compress (div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hb.ne') hj)
    (Nat.cast_ne_zero.mpr hd.ne')) hr hk hb he
  obtain ⟨l,hl⟩ := jet_exists (f:=f) j₀ (a₀+1) hr H.jet.base
  have hv' := H.coefficient hm ha ht hp hi hd' hv (by simpa using hdiv) hl
  rw [zero_mul] at hv'
  exact ⟨_,_,_,_,_,h,H,hl,(mul_eq_zero.mp hv').resolve_left
    (pow_ne_zero n (pow_ne_zero s H.unit))⟩

theorem Point.first {q j₀ : ℕ} (h : Point r s k b d m n u J v) (hj : J ≠ 0)
    (hb : 0 < b) (hd : 0 < d) (hr : 0 < r) (hk : 0 < k)
    (hm : 0 < m) (ht : 1 < q) (he : b*q+1 = r*k+s*k)
    (hp : s*n = r*m+j₀) (hj₀ : 0 < j₀) (hi : m*(r*k)+b*1 = 0+n*(s*k)+1)
    (hx : ∀ A B f g : K[X], EndForm r s k b A B u ((b:K)*J/d) →
      Terminal r s k b q A B f g u ((b:K)*J/d) → f.coeff 1 ≠ 0) : v ≠ 0 := by
  obtain ⟨A,B,R,h,hd',hv,hdiv⟩ := h
  obtain ⟨f,g,H⟩ := h.compress (div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hb.ne') hj)
    (Nat.cast_ne_zero.mpr hd.ne')) hr hk hb he
  obtain ⟨l,hl⟩ := jet_exists (f:=f) j₀ 2 hr H.jet.base
  have hv' := H.coefficient hm (by decide) ht hp hi hd' hv (by simpa using hdiv) hl
  have hn := hx A B f g h H
  have hc := hl.first_coeff (by decide)
  have hn' : l.coeff 1 ≠ 0 := by
    intro hl'
    rw [hl',mul_zero] at hc
    exact mul_ne_zero (by exact_mod_cast hj₀.ne' : (j₀:K) ≠ 0) hn hc.symm
  intro hz
  rw [hz,zero_mul] at hv'
  exact mul_ne_zero (pow_ne_zero n (pow_ne_zero s H.unit)) hn' hv'

variable {p : K → K}

omit [CharZero K] in
theorem Witness.orbit (h : Witness r s D c H k b d m n t f J p)
    (hk : 0 < k) (ht : 0 < t)
    (ho : ∀ x, f.rootMultiplicity x = k → x^t = z)
    (hn : ∀ z ∈ group f k, p z ≠ 0) : False := by
  have hs : group f k ⊆ (X^t-C z).roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset,mem_roots (X_pow_sub_C_ne_zero ht z),IsRoot,
      eval_sub,eval_pow,eval_X,eval_C]
    exact sub_eq_zero.mpr (ho x ((mem_group hk).mp hx))
  obtain ⟨A,ha,_⟩ := h.moments.interpolate h.nonempty hn
  have hd := (Finset.card_le_card hs).trans
    ((Multiset.toFinset_card_le _).trans (card_roots' _))
  rw [natDegree_X_pow_sub_C] at hd
  omega

end J2.Poles.Direct
