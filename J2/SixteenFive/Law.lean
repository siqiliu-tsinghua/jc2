module

public import J2.SixteenFive.Tests
public import J2.GD.Five23.Law

/-! # The two successive Hankel minors survive the correction from the simple orbit -/

@[expose] public section
noncomputable section
namespace J2.SixteenFive
open Polynomial Check GD

variable {K : Type*} [Field K] {P Q R H U V : Plane K}
    {u v a b z w t J : K} {f g A B T : K[X]} {m n i j l k : ℕ}
open scoped Classical
variable [CharZero K] {L : K[X]} {x r s d e : K}

/-- The four rows and the normalized coefficient of the source. -/
structure Equations (x u v w t : K) : Prop where
  law : Five23.Law (x^4) t
  one : 36*(x*v-u^2)^3 = x^4*(x^4-t)
  two : 12*(u*w-v^2)^2 + u^2*x^4 = 0

theorem equations (h : Jet 3 2 12 f g) (s : Jet 1 2 7 f L)
    (hf : f.natDegree ≤ 5) (hg : g.natDegree ≤ 7) :
    Equations (L.coeff 3) (L.coeff 4) (L.coeff 5) (L.coeff 6) (f.coeff 5*g.coeff 7) := by
  let σ := fun x => f.coeff (decode x)
  have hs (i : ℕ) : Check.eval σ (scaledBase 4 5 i) = (↑(4:ℕ):K)^i*f.coeff i :=
    scaled_base hf (by decide) _ _
  have ht := scaled_eval h (by decide) hs rfl Five23.large_checked
  have hl := scaled_eval s (by decide) hs rfl rows_checked
  have hz : Zeroes σ Five23.constraints := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    rw [List.mem_range'] at hi
    rw [ht _ (by omega),coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < i),mul_zero]
  have h₁ : Check.eval σ first = 0 := hz.block weight24
  have h₂ : Check.eval σ second = 0 := hz.block weight20
  simp only [first,second,fourth,minor,Five23.square,Check.eval_add,Check.eval_mul,
    eval_minus,eval_times,value_one,mul_one,hl 3 (by decide),hl 4 (by decide),
    hl 5 (by decide),hl 6 (by decide),hs 5,ht 7 (by decide)] at h₁ h₂
  norm_num at h₁ h₂
  refine ⟨Five23.jet_law h (s.lower (by decide)) hf hg,?_,?_⟩
  · linear_combination h₁/281474976710656
  linear_combination h₂/1099511627776

theorem Equations.nonzero (h : Equations x u v w t) (ht : t ≠ 0)
    (hd : 60*d^2 = -t) : x*v-u^2 ≠ 0 ∧ u*(w+d)-v^2 ≠ 0 := by
  have hh := h.law
  unfold Five23.Law at hh
  have hx : x ≠ 0 := by
    intro hz
    simp [hz,ht] at hh
  have hu : x*v-u^2 ≠ 0 := by
    intro hz
    have hs := h.one
    rw [hz,zero_pow (by decide : 3 ≠ 0),mul_zero,eq_comm,mul_eq_zero,
      or_iff_right (pow_ne_zero _ hx),sub_eq_zero] at hs
    rw [hs] at hh
    apply pow_ne_zero 2 ht
    linear_combination hh/16
  refine ⟨hu,fun he => ?_⟩
  have hn : u ≠ 0 := by
    intro hz
    simp [hz] at he
    simp [hz,he] at hu
  have hs := h.two
  rw [show u*w-v^2 = -(u*d) by linear_combination he] at hs
  have heq : 5*x^4 = t := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    linear_combination 5*hs-u^2*hd
  rw [← heq] at hh
  apply pow_ne_zero 8 hx
  linear_combination hh/48

end J2.SixteenFive
