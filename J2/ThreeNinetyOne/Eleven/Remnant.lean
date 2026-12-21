module

public import J2.ThreeNinetyOne.Eleven.QuadReject
public import J2.ThreeNinetyOne.Eleven.Contact

/-! # Eight remaining normalized shapes of the first row -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

variable {K : Type*} [Field K]
    {A B R S : K[X]} {β J δ z a b c d u v : K}
    {f g h r l t p q : Polynomial K} {n i j m k e : ℕ}

variable {s w T M : K[X]} {α γ ρ ξ : K}


theorem factor_contact (ha : a ≠ 0) (ht : t.coeff 0 = 1) (hd : t.natDegree ≤ 2)
    (hn : t.eval (place a) = 0) : ∃ b, t = L a*L b := by
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show t.IsRoot (place a) from hn)
  let p := C a⁻¹*q
  have he : t = L a*p := by
    have he' : -(place a)⁻¹ = a := by simp [place]
    have hl := linear_at (place_ne ha)
    rw [he'] at hl
    unfold p
    rw [hl,mul_assoc,← mul_assoc (C _),← map_mul,mul_inv_cancel₀ ha,map_one,one_mul,hq]
  rw [he,mul_coeff_zero,linear_zero,one_mul] at ht
  rw [he,natDegree_mul (linear_ne _) (ne_zero ht),lin_nat ha] at hd
  refine ⟨p.coeff 1,he.trans ?_⟩
  have hp := p.as_sum_range_C_mul_X_pow' (show p.natDegree < 2 by omega)
  exact congrArg (L a*·) (by simpa [Finset.sum_range_succ,ht,linear] using hp)

variable [CharP K 7] [IsAlgClosed K]

theorem TestRow.positive (ha : a ≠ 0) (ht : t.coeff 0 = 1) (hd : t.natDegree ≤ 2)
    (x : TestRow (L a^5*t) u v z) : t = 1 ∨ t = L a ∨ t = L a^2 := by
  by_cases hl : t.natDegree = 0
  · exact Or.inl (by rw [eq_C_of_natDegree_eq_zero hl,ht,map_one])
  obtain ⟨b,rfl⟩ := factor_contact ha ht hd (x.contact ha ht hd (by omega) (Or.inl rfl))
  by_cases hb : b = 0
  · exact Or.inr (Or.inl (by simp [hb,linear]))
  rw [show L a^5*(L a*L b) = L a^6*L b by ring] at x
  have he := x.contact ha (linear_zero b) (by rw [lin_nat hb]; decide)
    (lin_nat hb).ge (Or.inr rfl)
  rw [linear_place ha,div_eq_zero_iff,or_iff_left ha,sub_eq_zero] at he
  exact Or.inr (Or.inr (by rw [he,pow_two]))

/-- The non-pure possibility has a simple factor at the parameter -2a.
The eight pure exponents include both possible signs of the double jump. -/
def Remnant (f : K[X]) : Prop :=
  ∃ a : K, a ≠ 0 ∧
    ((∃ i ∈ [2,3,7,11,13,17,21,22], f = L a^(i:ℕ)) ∨ f = L a^7*L (-2*a)^4)

theorem Model.remnant (m : Model f g l) (he : Agree 49 (h^4) f)
    (x : Direction h u v z) : Remnant f := by
  cases m.shape with
  | plus a t ha ht hd hf hg =>
    have hx : Direction (L a^40*t) u v z := by
      apply x.form he (unit_origin_mul (unit_origin_pow (linear_zero a) 9) (unit_origin_pow ht 3))
      rw [hf]
      ring
    have hy : TestRow (L a^5*t) u v z :=
      hx.compact (unit_origin_pow (linear_zero a) 5) (by ring)
    refine ⟨a,ha,Or.inl ?_⟩
    rcases hy.positive ha ht hd with h₀|h₀|h₀
    · exact ⟨13,by decide,by rw [hf,h₀]; ring⟩
    · exact ⟨17,by decide,by rw [hf,h₀]; ring⟩
    exact ⟨21,by decide,by rw [hf,h₀]; ring⟩
  | minus a t ha ht hd hf hg =>
    have hx : Direction (L a^13*t) u v z := by
      apply x.form he (unit_origin_mul (unit_origin_pow (linear_zero a) 2) (unit_origin_pow ht 3))
      rw [hf]
      ring
    have hy : TestRow (L a^6*t) u v z := hx.compact (linear_zero a) (by ring)
    refine ⟨a,ha,?_⟩
    by_cases hl : t.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hl,ht,map_one,one_pow,mul_one] at hf
      exact Or.inl ⟨3,by decide,hf⟩
    obtain ⟨b,ht'⟩ := factor_contact ha ht hd (hy.contact ha ht hd (by omega) (Or.inr rfl))
    rw [ht'] at hf hg
    rcases m.contact_parameter ha hf hg with hb|hb|hb
    · rw [hb,show L (0:K) = 1 by simp [linear]] at hf
      exact Or.inl ⟨7,by decide,by rw [hf]; ring⟩
    · exact Or.inl ⟨11,by decide,by rw [hf,hb]; ring⟩
    exact Or.inr (by rw [hf,hb]; ring)
  | both a b t ha hb hn ht dt hf hg =>
    exact False.elim (m.no_mixed he x ha hb hn ht dt hf hg)
  | doublePlus a ha hf => exact ⟨a,ha,Or.inl ⟨22,by decide,hf⟩⟩
  | doubleMinus a ha hf => exact ⟨a,ha,Or.inl ⟨2,by decide,hf⟩⟩

end J2.ThreeNinetyOne.Eleven
