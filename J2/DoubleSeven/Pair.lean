module

public import J2.DoubleSeven.Obstruction

/-! # The only remaining exterior profile has multiplicities sixteen, sixteen and eight -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {F G H f p : K[X]} {P Q Z W : Plane K}
    {r s u v a c d h l q t e k x y i₀ i₁ i₂ A α J j w₀ w₁ π₀ π₁ ν₀ ν₁ : K}

open Good TwoTwentyEight

theorem Rows.endpoints (o : Rows Z α F G H) (z : Clearing P Q Z) (g : Twin P Q W f J) :
    ∃ j h π₀ ν₀ r s π₁ ν₁ u v, Endpoint F G H α J (-1) 0 j π₀ ν₀ r s ∧
      Endpoint F G H α J 1 1 (j*h) π₁ ν₁ u v ∧ h ≠ 0 ∧
      (ν₀/π₀^5)*h^3 = -(ν₁/π₁^5) := by
  obtain ⟨j,p,m,r,s,h₀⟩ := o.endpoint (.inl ⟨rfl,rfl⟩) z g
  obtain ⟨d,q,n,u,v,h₁⟩ := o.endpoint (.inr ⟨rfl,rfl⟩) z g
  refine ⟨j,d/j,p,m,r,s,q,n,u,v,h₀,?_,div_ne_zero h₁.unit h₀.unit,?_⟩
  · rw [mul_div_cancel₀ _ h₀.unit]; exact h₁
  · have he := h₀.ratio h₁ o.nz
    rw [div_mul_eq_mul_div,div_eq_iff (pow_ne_zero _ h₀.pn),← neg_div,div_mul_eq_mul_div,
      eq_div_iff (pow_ne_zero _ h₁.pn)]
    linear_combination he

theorem Pair.impossible (g : Pair P Q W f J a c p) : False := by
  obtain ⟨i₀,i₁,i₂,rfl⟩ := Extra.as_cubic g.monic_cubic g.degree_cubic c
  obtain ⟨Z,z⟩ := g.toTwin.clear
  obtain ⟨α,F,G,H,o⟩ := z.rows g.toTwin
  obtain ⟨j,h,p,m,r,s,q,n,u,v,h₀,h₁,hh,ht⟩ := o.endpoints z g.toTwin
  obtain ⟨B,hb⟩ := over_prime K ClockSystem.split_prime
  obtain ⟨i,g₀⟩ := Extra.choose B h₀.angle
  obtain ⟨k,g₁⟩ := Extra.choose B h₁.angle
  let e := a/j
  let d := j/a
  have hd : d ≠ 0 := div_ne_zero h₀.unit g.slope_ne
  have he : d*e = 1 := (div_mul_div_cancel₀ g.slope_ne).trans (div_self h₀.unit)
  have ha : a = j*e := (mul_div_cancel₀ _ h₀.unit).symm
  obtain ⟨l,q₀,t,b⟩ := (g.short z o).panels h₀ h₁ ha
  have hc := Extra.scaled b ha (show j = a*d from (mul_div_cancel₀ _ g.slope_ne).symm) g.slope_ne
  obtain ⟨z₀,z₁,w⟩ := b.coupled h₀ h₁ hh rfl rfl
  exact Extra.impossible g z o hc w g₀ g₁ ht hd he rfl rfl

theorem Twin.triple (g : Twin P Q W f J) :
    ∃ U V W a b c u w, Three U V W f J a b c u w := by
  rcases g.groups with ⟨_,_,_,_,_,_,h⟩|h
  · exact h.impossible.elim
  · exact h

end J2.DoubleSeven
