module

public import J2.ElevenFive.Radical
public import J2.ElevenFive.Setup

/-! # The ordinary constraints leave three pure marks and two positive factors -/

@[expose] public section
noncomputable section
namespace J2.ElevenFive
open Polynomial IsLocalRing

variable {K : Type*} [Field K] {A B p q S T U V N Z F G f g l : K[X]}
    {κ J u v a b c d r : K} {i j k m n : ℕ}


inductive Shape29 (f : K[X]) (u a d : K) : Prop
  | pure (j : ℕ) (hj : j = 2 ∨ j = 5 ∨ j = 10)
      (hf : f = Good.linear 1^j) (ha : a = 0) (hd : d = 0)
  | extra (t : K) (ht : t = 0 ∨ t^2+20*t+25 = 0)
      (hf : f = family 7 3 t) (ha : a = (25+24*t+8*t^2+t^3)*u)
      (hd : d = (9+7*t+21*t^2+21*t^3)*u^2)

theorem prepend {σ : ℕ → K} {x : Check.Sum} {l : List Check.Sum}
    (h : Check.eval σ x = 0) (hz : Check.Zeroes σ l) : Check.Zeroes σ (x::l) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl|he
  · exact h
  exact hz q he

open Ordinary

theorem System.survives [CharP K 29] {t : K} {W : K[X]} (h : System f p N Z W c d)
    (he : Active p N Z W c d) (hm : Mark f t) :
    N.coeff 0 ≠ 0 ∧ c = 0 ∧ Shape29 f (N.coeff 0) (N.coeff 25) d := by
  have hv := h.active he
  cases hm with
  | positive t ht =>
    have hp := positive (env t (N.coeff 0) (N.coeff 25) c d) ht
    obtain ⟨hc,ha,hd,hs⟩ := Positive.constraints (prepend hp (Positive.necessary h hp))
    have hu : N.coeff 0 ≠ 0 := by
      intro hz
      simp [hz,ha,hc,hd] at hv
    refine ⟨hu,hc,?_⟩
    have hh := (mul_eq_zero.mp hs).resolve_right hu
    by_cases ht : t = 1
    · subst t
      have h₀ : (29:K) = 0 := CharP.cast_eq_zero K 29
      refine .pure 10 (by decide) (by rw [family,← pow_add]) ?_ ?_
      · linear_combination ha + 2 * N.coeff 0 * h₀
      · linear_combination hd + 2 * N.coeff 0^2 * h₀
    apply Shape29.extra t _ rfl ha hd
    exact (mul_eq_zero.mp hh).imp_left fun he =>
      (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr ht)
  | negative t ht =>
    have hp := negative (env t (N.coeff 0) (N.coeff 25) c d) ht
    obtain ⟨hc,ha,hd,hs⟩ := Negative.constraints (prepend hp (Negative.necessary h hp))
    have hu : N.coeff 0 ≠ 0 := by
      intro hz
      simp [hz,ha,hc,hd] at hv
    refine ⟨hu,hc,?_⟩
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hs).resolve_right hu) with ht|ht
    · subst t
      exact .pure 2 (by decide) (by simp [family,Good.linear]) ha hd
    · have := sub_eq_zero.mp ht
      subst t
      exact .pure 5 (by decide) (by rw [family,← pow_add]) ha hd
  | mixed t hn _ ht =>
    have hp := Ordinary.mixed (env t (N.coeff 0) (N.coeff 25) c d) hn ht
    obtain ⟨hc,ha,hd,hu⟩ := Mixed.constraints (prepend hp (Mixed.necessary h hp))
    simp [hu,ha,hc,hd] at hv

theorem Setup.survives {O : ValuationSubring K} [CharP (ResidueField O) 29] (s : Setup O) :
    residue O (s.N.coeff 0) ≠ 0 ∧ residue O s.c = 0 ∧
      Shape29 (s.f.map (residue O)) (residue O (s.N.coeff 0))
        (residue O (s.N.coeff 25)) (residue O s.d) := by
  simpa only [coeff_map] using (s.system.map (residue O)).survives s.active s.mark

end J2.ElevenFive
