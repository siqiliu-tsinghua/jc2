module

public import J2.FiveMixed.Double
public import J2.Poles.SimpleSquare
public import J2.Cover.Representatives
public import J2.Cover.Recover
public import J2.Residue.ConjugatePair
public import J2.Residue.RootSum

/-! # The ordinary residue on the fivefold orbits, normalized by the simple origin -/

@[expose] public section
noncomputable section
namespace J2.FiveMixed
open Polynomial Residue Poles Cluster GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {f L S T A B : K[X]} {J a b w v : K} {i j k m n : ℕ}

open scoped Classical

/-- Contributions on each fivefold orbit divided by the contribution at
    zero. At a simple orbit the squared amplitude is fixed. -/
structure Balance (L : K[X]) (g : K → K) : Prop where
  sum : (∑ a ∈ L.roots.toFinset, g a) = -1
  simple : ∀ a, L.rootMultiplicity a = 1 →
    5*(a*eval a (derivative L))^3*(g a)^2 = (L.eval 0)^3

omit [IsAlgClosed K] [CharZero K] in
theorem deriv (h : Orbits f L 5 1) (z : K) :
    eval z (derivative f) = L.eval (z^5)+5*z^5*eval (z^5) (derivative L) := by
  rw [h.split,pow_one,derivative_mul,derivative_X,derivative_expand,
    one_mul,eval_add,eval_mul,eval_X,eval_mul,expand_eval,expand_eval,
    eval_mul,eval_pow,eval_X,eval_natCast]
  norm_num
  ring

theorem balance (h : Face 2 3 4 14 16 P Q f J) (ho : Orbits f L 5 1)
    (hp : Cover.Character 4 5 3 P) (hq : Cover.Character 4 5 2 Q)
    (hh : AtIndex P Q 32 256 3 0) :
    ∃ g, Balance L g ∧ (coeffX P 1 = 0 → ∀ b, L.rootMultiplicity b = 2 → g b = 0) := by
  have he : border P = C 1*f^2 := by simpa using h.first
  obtain ⟨w,hs,hw⟩ := hh.root_sum he one_ne_zero h.monic h.degree
    (by decide) (by decide) (by decide)
  have get (z : K) (hz : 0 < f.rootMultiplicity z) :=
    hw z ((rootMultiplicity_pos h.monic.ne_zero).mp hz)
  have sqr (z : K) (hz : f.rootMultiplicity z = 1) :
      6*(w z)^2*(eval z (derivative f))^3 = J/5 := by
    have hv := get z (by omega)
    rw [hz] at hv
    have ht := (h.chart hz (by decide)).simple_square (d := 5) he
      (show border Q = C 1*f^3 by simpa using h.second) h.equation hz
      (by decide +kernel) (by decide) rfl rfl (by decide) (by decide) hv
    norm_num at ht
    exact ht
  have h₀ := sqr 0 ho.order_zero
  rw [deriv ho] at h₀
  norm_num at h₀
  have hn : w 0 ≠ 0 := by
    intro hz
    rw [hz] at h₀
    norm_num at h₀
    exact div_ne_zero h.jn (by norm_num : (5:K) ≠ 0) h₀.symm
  have agree (z : K) (hz : z ∈ f.roots.toFinset) (v : K) (hv : v ∈ f.roots.toFinset)
      (heq : v^5 = z^5) : w z = w v := by
    by_cases hz' : z = 0
    · subst z
      have : v = 0 := by simpa using heq
      rw [this]
    have hv' : v ≠ 0 := fun h => pow_ne_zero 5 hz' (by rw [← heq,h]; norm_num)
    have ht : f.rootMultiplicity v = f.rootMultiplicity z := by
      rw [ho.order hz',ho.order hv',heq]
    have hj := (root_mem ho.full_ne).mp hz
    have hv₁ := get v ((root_mem ho.full_ne).mp hv)
    rw [ht] at hv₁
    exact Cover.agree hp hq (by decide) (a := 4) (by decide) (by decide)
      (by omega) (by decide) hz' heq (get z hj) hv₁
  obtain ⟨p,heq,_,ht⟩ := ho.representatives agree
  have order (a : K) (ha : 0 < L.rootMultiplicity a) :
      f.rootMultiplicity (p a) = L.rootMultiplicity a := by
    have hn : p a ≠ 0 := by
      intro h
      have : a = 0 := by rw [← heq a,h]; norm_num
      subst a
      exact ho.nz ((rootMultiplicity_pos ho.ne).mp ha)
    rw [ho.order hn,heq]
  refine ⟨fun a => 5*w (p a)/w 0,⟨?_,?_⟩,?_⟩
  · have hz : (0:K) ∈ f.roots.toFinset :=
      (root_mem ho.full_ne).mpr (by rw [ho.order_zero]; decide)
    rw [← Finset.sum_erase_add _ _ hz,ht] at hs
    simp only [div_eq_mul_inv,← Finset.sum_mul,← Finset.mul_sum]
    rw [← div_eq_mul_inv,div_eq_iff hn]
    push_cast at hs
    linear_combination hs
  · intro a ha
    have hh := sqr (p a) ((order a (by omega)).trans ha)
    rw [deriv ho,heq,show L.eval a = 0 from (rootMultiplicity_pos ho.ne).mp
      (by omega),zero_add] at hh
    field_simp
    linear_combination (hh-h₀)/6
  intro hu b hb
  have hv := get (p b) (by rw [order b (by omega),hb]; decide)
  have hr := (order b (by omega)).trans hb
  rw [hr] at hv
  dsimp only
  rw [double_zero (by rw [center_first,hu,zero_comp]) (h.chart hr (by decide)) hv,
    mul_zero,zero_div]

end J2.FiveMixed
