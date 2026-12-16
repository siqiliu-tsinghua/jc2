module

public import J2.Fourteen23.Reduction
public import J2.ElevenFive.Constant
public import J2.Good.Pair
public import J2.OneFifty.Endgame

/-! # Two possible single-root reductions of the fourteenfold angle -/

@[expose] public section
noncomputable section
namespace J2.Fourteen23
open Polynomial Good

variable {K : Type*} [Field K] {f g l : Polynomial K} {a : K}
local notation "L" => Good.linear

theorem small (a : K) : contract 23 (L a^3) = 1 := by
  ext i
  rw [coeff_contract (by decide),ElevenFive.coeff_linear]
  by_cases hi : i = 0
  · simp [hi]
  rw [Nat.choose_eq_zero_of_lt (show 3 < i*23 by omega),Nat.cast_zero,zero_mul,coeff_one,
    ite_eq_right hi]

variable [CharP K 23]

theorem Special.middle (h : Special (L a^8) (L a^12) (L a^1)) (ha : a ≠ 0) : False := by
  have hh := h.test a (by ring)
  rw [show (L a^8)^2*(L a^12)^20 = L a^3*(L a^11)^23 by ring,
    Good.contract_mul_power (by decide),small,one_mul,Polynomial.map_pow,Polynomial.map_pow] at hh
  have hn := (Polynomial.map_ne_zero_iff (frobenius K 23).injective).mpr (linear_ne a)
  have he : (L a).map (frobenius K 23) = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 12 hn)
    linear_combination hh
  rw [← Polynomial.map_one (frobenius K 23)] at he
  have ht := congrArg (fun f : K[X] => f.coeff 1)
    (Polynomial.map_injective _ (frobenius K 23).injective he)
  exact ha (by simpa [Good.linear] using ht)

theorem Special.shape [IsAlgClosed K] (h : Special f g l) :
    ∃ t : K, t ≠ 0 ∧ ((f = L t^1 ∧ g = L t^13) ∨ (f = L t^9 ∧ g = L t^2)) := by
  let S := fun a => Kind (f.rootMultiplicity a) (g.rootMultiplicity a) (l.rootMultiplicity a)
  have hx : ∃ a : K, a ≠ 0 ∧ S a := by
    rcases h.active with hf|hg|hl
    · obtain ⟨a,ha,he⟩ := Good.get_root h.f0 hf
      exact ⟨a,ha,(h.kind a).resolve_left fun hz => he.ne' hz.1⟩
    · obtain ⟨a,ha,he⟩ := Good.get_root h.g0 hg
      exact ⟨a,ha,(h.kind a).resolve_left fun hz => he.ne' hz.2.1⟩
    obtain ⟨a,ha,he⟩ := Good.get_root h.l0 hl
    exact ⟨a,ha,(h.kind a).resolve_left fun hz => he.ne' hz.2.2⟩
  obtain ⟨a,ha,hs⟩ := hx
  have hm (t : K) (hat : a ≠ t) := (h.kind t).resolve_right fun ht => by
    have := (other_order (Good.ne_zero h.f0) rfl hat).trans h.df
    have := (other_order (Good.ne_zero h.g0) rfl hat).trans h.dg
    unfold S Kind at hs
    unfold Kind at ht
    omega
  have hf := Good.single h.f0 ha (fun t x => (hm t x).1)
  have hg := Good.single h.g0 ha (fun t x => (hm t x).2.1)
  have hl := Good.single h.l0 ha (fun t x => (hm t x).2.2)
  refine ⟨-a⁻¹,by simp [ha],?_⟩
  rcases hs with ⟨hi,hj,hk⟩|⟨hi,hj,hk⟩|⟨hi,hj,hk⟩
  · exact .inl ⟨by rwa [hi] at hf,by rwa [hj] at hg⟩
  · rw [hi] at hf
    rw [hj] at hg
    rw [hk] at hl
    rw [hf,hg,hl] at h
    exact (h.middle (by simp [ha])).elim
  exact .inr ⟨by rwa [hi] at hf,by rwa [hj] at hg⟩

end J2.Fourteen23
