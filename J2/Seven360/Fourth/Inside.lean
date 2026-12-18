module

public import J2.Seven360.Fourth.Aligned

/-! # Excluding either finite pattern of exterior measurements -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Fourth

open TwoTwentyEight DoubleSeven Seven348.Cleared Seven348.Triple
open Residue hiding line

variable {K : Type*} [Field K] {P Q U V Z : Plane K} {s : Finset K}
    {f T N H L F G M A B D R : K[X]} {ε g J a b c d z w u : K} {n i j k : ℕ}


variable [CharZero K] [IsAlgClosed K]

theorem Interior.global_shift (t : Interior P Q f M A N H L J z)
    (h : Grid P Q Z {z,-z}) (r : Rows Z (nodes {z,-z}) A N H L)
    {U : K[X]} (hu : U.eval 0 ≠ 0) (p : Shifted Z z b c U B D) : False := by
  have hv := t.distinct
  rw [base_pair hv] at r
  have ⟨h₀,hv₀⟩ := chosen_zero hv t.sites h b c r.lead
  have h₁ := chosen hv t.sites h b c (i := 1) (by decide) (by decide) rfl r.first
  have h₂ := chosen hv t.sites h b c (i := 2) (by decide) (by decide) rfl r.second
  have h₃ := chosen hv t.sites h b c (i := 3) (k := 0) (R := L) (by decide) (by decide) rfl
    (by rw [pow_zero,one_mul];exact r.third)
  obtain ⟨⟨_,_,x⟩,_⟩ := t.data
  have hz : observed Z z b c 0 0 0 = 0 := by
    rw [p 0 0 0 (by decide) (by decide) (by decide) (by decide),coeff_X_pow_mul',
      ite_eq_right (by decide)]
  have he : A.eval z = A.eval (-z) := by
    have hh := read_one A z
    rw [← h₀,hz,map_zero,mul_zero,zero_add] at hh
    rw [coincide hh (base_zero _),coincide hh (base_neg _),eval_C,eval_C]
  have hn := p.anchor (hv₀ _ (by decide)) h₁ hu x.scale.1
  obtain ⟨W,hw,q⟩ := p.reduce hn
  have hd := q.profile (hw.trans_ne hu) (fun k => by
    by_cases hk : k = 0
    · exact hk.symm ▸ hz
    exact hv₀ k (by omega)) (by
      rw [p.start]
      exact mul_ne_zero hn (pow_ne_zero _ (pow_ne_zero _ hu))) h₁ h₂ h₃
  apply t.quadratic hd he ⟨h₁.top_dvd,h₂.top_dvd,h₃.top_dvd⟩
    (fun e => ⟨h₁.near_dvd (by decide) e,h₂.near_dvd (by decide) e,
      h₃.near_dvd (by decide) e⟩) _ rfl rfl
  rw [pairPoly,q.constant (by decide),q.constant (by decide),C_comp,C_comp,mul_comm X]

theorem inside (h : Sites 20 P Q f J {z,-z} M) (hz : z ≠ -z) (t : Grid P Q Z {z,-z})
    {U : K[X]} (hu : U.eval 0 ≠ 0) (p : Regular Z z U B D ∨ Shifted Z z b c U B D) :
    False := by
  obtain ⟨A,N,H,L,r⟩ := rows t h
  have v : Interior P Q f M A N H L J z := ⟨hz,h,Z,t,r⟩
  exact p.elim (v.global_regular r) (v.global_shift t r hu)

end Fourth

end J2.Seven360
