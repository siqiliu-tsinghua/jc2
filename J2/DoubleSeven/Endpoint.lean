module

public import J2.DoubleSeven.Reading

/-! # Shared source invariant and angular observations at the two endpoints -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles
open Residue hiding line

variable {K : Type*} [Field K] [CharZero K] {P Q R Z W : Plane K}
    {z ε J m u w a b c d α p ν r s : K} {i j k : ℕ}
    {F G H A B D L M N f g : K[X]}

open TwoTwentyEight
open Check (value)
variable {σ : ℕ → K}

structure Endpoint (F G H : K[X]) (α J ε z d p ν r s : K) : Prop where
  angle : Angle p ν r s
  unit : d ≠ 0
  pn : p ≠ 0
  source : ν*ε*α^5 = J*d^3*p^5
  first : F.eval z = d
  second : G.eval z = d^2*r
  third : H.eval z = d^3*s
  flow : ∃ u w a b, Flow F G H ε z u w a b

omit [CharZero K] in
theorem Rows.scan (h : Rows Z α F G H) (e : EndPoint z ε) :
    entry (center z Z) 4 6 = α ∧
    entry (center z Z) 5 4 = α*F.eval z ∧
    entry (center z Z) 6 2 = α*G.eval z ∧
    entry (center z Z) 7 0 = α*H.eval z := by
  rw [Profile.value h.base (by decide) e,Profile.value h.first (by decide) e,
    Profile.value h.second (by decide) e,Profile.value h.third (by decide) e]
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num

omit [CharZero K] in
theorem Rows.scaled (h : Rows Z α F G H) (e : EndPoint z ε)
    (t : Calibrated P (MvPolynomial.C ε*center z Z) (ε*m) J d σ) :
    α = m*d^4*value σ 257 ∧ α*F.eval z = m*d^5*value σ 257 ∧
    α*G.eval z = m*d^6*value σ 269 ∧ α*H.eval z = m*d^7*value σ 271 := by
  have ht (i j : ℕ) (he : 2*i+1*j = 14) :
      entry (center z Z) i j = m*d^i*value σ (Check.label (32+i)) := by
    have he' := t.quotient i j he
    rw [entry_scale] at he'
    apply mul_left_cancel₀ (show ε ≠ 0 by intro he; have := e.sq; simp [he] at this)
    linear_combination he'
  obtain ⟨h₄,h₅,h₆,h₇⟩ := h.scan e
  rw [← h₄]
  refine ⟨ht 4 6 rfl,?_,?_,?_⟩
  · rw [h₄,← h₅,t.same]; exact ht 5 4 rfl
  · rw [h₄,← h₆]; exact ht 6 2 rfl
  · rw [h₄,← h₇]; exact ht 7 0 rfl

theorem Rows.at_site (h : Rows Z α F G H) (e : EndPoint z ε)
    (t : Clearing P Q Z)
    (v : Site (center z P) (center z Q) (MvPolynomial.C ε*center z Z) (ε*m) J) :
    ∃ d p ν r s, Endpoint F G H α J ε z d p ν r s := by
  obtain ⟨d,σ,u⟩ := v.normalize
  obtain ⟨he,hf,hg,hh⟩ := h.scaled e u
  let p := value σ 257
  have hp : p ≠ 0 := fun hz => h.nz (by rw [he,show value σ 257 = 0 from hz,mul_zero])
  let r := value σ 269/p
  let s := value σ 271/p
  have hr : value σ 257*r = value σ 269 := mul_div_cancel₀ _ hp
  have hs : value σ 257*s = value σ 271 := mul_div_cancel₀ _ hp
  refine ⟨d,p,_,r,s,⟨σ,u.frame,u.same,rfl,rfl,hr,hs⟩,u.dn,hp,?_,?_,?_,?_,h.flow t v e⟩
  · rw [he,← u.constant]
    unfold p
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ring
  · apply mul_left_cancel₀ h.nz
    rw [hf,he]; ring
  · apply mul_left_cancel₀ h.nz
    rw [hg,he,← hr]; ring
  · apply mul_left_cancel₀ h.nz
    rw [hh,he,← hs]; ring

theorem Rows.endpoint [IsAlgClosed K] (h : Rows Z α F G H) (e : EndPoint z ε)
    (t : Clearing P Q Z) (v : Twin P Q R f J) :
    ∃ d p ν r s, Endpoint F G H α J ε z d p ν r s := by
  obtain ⟨M,hm⟩ := v.factor
  exact h.at_site e t (t.site v hm e)

omit [CharZero K] in
theorem Endpoint.ratio {d' p' ν' r' s' : K} (h₀ : Endpoint F G H α J (-1) 0 d p ν r s)
    (h₁ : Endpoint F G H α J 1 1 d' p' ν' r' s') (ha : α ≠ 0) :
    (d'/d)^3 * (ν*p'^5) = -(ν'*p^5) := by
  rw [div_pow,div_mul_eq_mul_div,div_eq_iff (pow_ne_zero _ h₀.unit)]
  apply mul_left_cancel₀ (pow_ne_zero 5 ha)
  linear_combination -d'^3*p'^5*h₀.source + d^3*p^5*h₁.source

end J2.DoubleSeven
