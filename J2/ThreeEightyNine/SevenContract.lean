module

public import J2.ThreeEightyNine.SevenSites

/-! # The contracted polynomial excludes three degenerate reductions -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Seven
open Polynomial Good

variable {K : Type*} [Field K]
    {f g l u : K[X]} {a b t J : K} {i j k n : ℕ}

local notation "L" => Good.linear

private theorem small (a : K) (hk : k < 23) : contract 23 (L a^k) = 1 := by
  ext i
  rw [coeff_contract (by decide),ElevenFive.coeff_linear]
  by_cases hi : i = 0
  · simp [hi]
  rw [Nat.choose_eq_zero_of_lt (by omega : k < i*23),Nat.cast_zero,zero_mul,coeff_one,
    ite_eq_right hi]

variable [CharP K 23]
local notation "Φ" => frobenius K 23

private theorem unit (a : K) : (L a).map Φ ≠ 0 :=
  (Polynomial.map_ne_zero_iff (frobenius K 23).injective).mpr (Good.linear_ne _)

private theorem no_unit (ha : a ≠ 0) (he : (L a).map Φ = 1) : False := by
  have hh := congrArg (fun f => coeff f 1) he
  simp [Good.linear,ha] at hh

theorem empty (ha : a ≠ 0) (h : Special 1 1 (L a^23)) : False := by
  have hh := h.contraction
  have h₀ : contract 23 (1 : K[X]) = 1 := by simpa using small (0:K) (by decide : 0 < 23)
  rw [one_pow,one_pow,mul_one,derivative_one,mul_zero,zero_mul,mul_one,
    show contract 23 (0 : K[X]) = 0 by ext; rw [coeff_contract (by decide),coeff_zero,coeff_zero],add_zero,h₀,one_pow,mul_one,Good.contract_power (by decide)] at hh
  have hh' := congrArg (fun f : K[X] => f.coeff 1) hh
  rw [coeff_add,coeff_map,euler_coeff,coeff_map] at hh'
  have hx : (2:K) ≠ 0 := by
    rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 23]; decide
  apply mul_ne_zero hx ((map_ne_zero (frobenius K 23)).mpr ha)
  simp [Good.linear,coeff_one] at hh'
  linear_combination -hh'

theorem pure_three (ha : a ≠ 0) (h : Special (L a^3) (L a^7) (L a^21)) : False := by
  have hz : L (0:K) = 1 := by simp [Good.linear]
  have hh := h.test 0 (by rw [hz]; ring)
  rw [hz,Polynomial.map_one,one_pow,mul_one,show 7-1 = 6 by rfl,
    show (L a^3)^6*(L a^7)^19 = L a^13*(L a^6)^23 by ring,
    Good.contract_mul_power (by decide),small _ (by decide),one_mul,
    Polynomial.map_pow,Polynomial.map_pow] at hh
  apply no_unit ha
  apply mul_left_cancel₀ (pow_ne_zero 6 (unit a))
  linear_combination -hh

theorem pure_six (ha : a ≠ 0) (h : Special (L a^6) (L a^14) (L a^19)) : False := by
  have hh := h.test a (by ring)
  rw [show 7-1 = 6 by rfl,
    show (L a^6)^6*(L a^14)^19 = L a^3*(L a^13)^23 by ring,
    Good.contract_mul_power (by decide),small _ (by decide),one_mul,
    Polynomial.map_pow,Polynomial.map_pow] at hh
  apply no_unit ha
  apply mul_left_cancel₀ (pow_ne_zero 14 (unit a))
  linear_combination hh

theorem mixed (h : Special (L a*L b^5) (L a^10*L b^4) (L a^7*L b^12)) :
    (L a^12*L b^14).coeff 23 = 0 := by
  have hh := h.test a (by ring)
  rw [show 7-1 = 6 by rfl,
    show (L a*L b^5)^6*(L a^10*L b^4)^19 =
      L a^12*L b^14*(L a^8*L b^4)^23 by ring,
    Good.contract_mul_power (by decide)] at hh
  simp only [Polynomial.map_mul,Polynomial.map_pow] at hh
  have he : contract 23 (L a^12*L b^14) = 1 := by
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 10 (unit a)) (pow_ne_zero 4 (unit b)))
    linear_combination hh
  have ht := congrArg (fun f => coeff f 1) he
  rwa [coeff_contract (by decide),one_mul,coeff_one,ite_eq_right (by decide : 1 ≠ (0:ℕ))] at ht

inductive Possible (f : K[X]) : Prop
  | single (a : K) (ha : a ≠ 0) (i : ℕ) (hi : i = 1 ∨ i = 5 ∨ i = 7) (hf : f = L a^i)
  | double (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) (hf : f = L a*L b^5)
      (he : (L a^12*L b^14).coeff 23 = 0)

variable [IsAlgClosed K]

theorem Special.both (h : Special f g l) (ha : Special.site f g l a)
    (hb : Special.site f g l b) (hab : a ≠ b)
    (hna : a ≠ 0) (hnb : b ≠ 0)
    (hi : f.rootMultiplicity a = 1) (hj : f.rootMultiplicity b = 5) :
    Possible f := by
  have hz (t : K) (hat : a ≠ t) (hbt : b ≠ t) := h.isolated ha hb hab hat hbt
  have hf := Good.pair h.f0 hna hnb hab (fun t u v => (hz t u v).1)
  have hg := Good.pair h.g0 hna hnb hab (fun t u v => (hz t u v).2.1)
  have hl := Good.pair h.l0 hna hnb hab (fun t u v => (hz t u v).2.2)
  unfold Special.site Kind at ha hb
  rw [hi,hj,pow_one] at hf
  rw [show g.rootMultiplicity a = 10 by omega,show g.rootMultiplicity b = 4 by omega] at hg
  rw [show l.rootMultiplicity a = 7 by omega,show l.rootMultiplicity b = 12 by omega] at hl
  rw [hf,hg,hl] at h
  exact .double _ _ (by simp [hna]) (by simp [hnb]) hf (mixed h)

theorem Special.classify (h : Special f g l) : Possible f := by
  obtain ⟨a,hna,ha⟩ := h.active_kind
  have ha' : -a⁻¹ ≠ 0 := by simp [hna]
  by_cases he : ∃ b, a ≠ b ∧ Special.site f g l b
  · obtain ⟨b,hab,hb⟩ := he
    have hnb : b ≠ 0 := by
      intro e
      subst b
      have aux (f : K[X]) (hf : f.coeff 0 = 1) : f.rootMultiplicity 0 = 0 :=
        rootMultiplicity_eq_zero (by simp [IsRoot,← coeff_zero_eq_eval_zero,hf])
      simp [site,Kind,aux f h.f0,aux g h.g0,aux l h.l0] at hb
    have hf := Good.pair h.f0 hna hnb hab (fun t u v => (h.isolated ha hb hab u v).1)
    rcases h.pair_kind ha hb hab with ⟨hi,hj⟩|⟨hi,hj⟩|⟨hi,hj⟩|⟨hi,hj⟩
    · rw [hi,hj,pow_zero,one_mul] at hf
      exact .single _ (by simp [hnb]) 7 (by decide) hf
    · rw [hi,hj,pow_zero,mul_one] at hf
      exact .single _ ha' 7 (by decide) hf
    · exact h.both ha hb hab hna hnb hi hj
    · exact h.both hb ha hab.symm hnb hna hj hi
  have hz (t : K) (ht : a ≠ t) := (h.at_point t).resolve_right fun h' => he ⟨t,ht,h'⟩
  have hf := Good.single h.f0 hna (fun t u => (hz t u).1)
  have hg := Good.single h.g0 hna (fun t u => (hz t u).2.1)
  have hl := Good.single h.l0 hna (fun t u => (hz t u).2.2)
  rw [hf,hg,hl] at h
  rcases ha with ⟨hi,hj,hk⟩|⟨hi,-⟩|⟨hi,hj,hk⟩|⟨hi,-⟩|⟨hi,hj,hk⟩|⟨hi,-⟩
  · rw [hi,hj,hk,pow_zero] at h
    exact (empty ha' h).elim
  · exact .single _ ha' _ (by omega) hf
  · rw [hi,hj,hk] at h
    exact (pure_three ha' h).elim
  · exact .single _ ha' _ (by omega) hf
  · rw [hi,hj,hk] at h
    exact (pure_six ha' h).elim
  · exact .single _ ha' _ (by omega) hf

end J2.ThreeEightyNine.Seven
