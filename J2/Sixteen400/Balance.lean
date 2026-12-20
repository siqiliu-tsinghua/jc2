module

public import J2.Sixteen400.Square

/-! # Normalizing the weighted residue at the simple origin -/

@[expose] public section
noncomputable section
namespace J2.Sixteen400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD

variable [CharZero K] [IsAlgClosed K]

open scoped Classical

structure Balance (l : K[X]) (g : K → K) : Prop where
  sum : (∑ a ∈ l.roots.toFinset, g a) = -1
  square : ∀ a, l.rootMultiplicity a = 1 →
    180*(slope l a)^7*(g a)^2 = (l.eval 0)^5*(12*slope l a+11*bend l a)^2

theorem balance (h : Face 3 4 4 14 16 P Q f J) (ho : Orbits f l 5 1)
    (hl : Opposite.masses l = [1,1,1])
    (hp : Cover.Character 4 5 2 P) (hq : Cover.Character 4 5 1 Q)
    (hh : AtIndex P (y K*Q) 48 256 7 0) : ∃ g, Balance l g := by
  obtain ⟨W,p,hc⟩ := correction h ho.order_zero (simple ho hl)
  have he : border P = C 1*f^3 := by simpa using h.first
  obtain ⟨w,hs,hw⟩ := hh.root_sum he one_ne_zero h.monic h.degree
    (by decide) (by decide) (by decide)
  have get (z : K) (hz : 0 < f.rootMultiplicity z) :=
    hw z ((rootMultiplicity_pos h.monic.ne_zero).mp hz)
  have sqr (z : K) (hz : f.rootMultiplicity z = 1) :
      2160*(derivative f).eval z^7*(w z)^2 =
        J*(6*(derivative f).eval z-11*z*(derivative (derivative f)).eval z)^2 := by
    have hv := get z (by omega)
    rw [hz,mul_one] at hv
    exact hc.weight h.monic.ne_zero h.jn hz h.first hv (by decide)
  have h₀ : 60*(l.eval 0)^5*(w 0)^2 = J := by
    have hv := sqr 0 ho.order_zero
    rw [FiveMixed.deriv ho] at hv
    norm_num at hv
    apply mul_left_cancel₀ (pow_ne_zero 2 ho.nz)
    linear_combination hv/36
  have hn : w 0 ≠ 0 := by
    intro hz
    rw [hz] at h₀
    simp [h.jn.symm] at h₀
  have hq' : Cover.Character 4 5 (1*4+1) (y K*Q) := by
    simpa using hq.weight (by decide) 1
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
    exact Cover.agree hp hq' (by decide) (a := 4) (by decide) (by decide)
      (by omega) (by decide) hz' heq (get z hj) hv₁
  obtain ⟨p,heq,_,ht⟩ := ho.representatives agree
  have order (a : K) (ha : 0 < l.rootMultiplicity a) :
      f.rootMultiplicity (p a) = l.rootMultiplicity a := by
    have hn : p a ≠ 0 := by
      intro h
      have : a = 0 := by rw [← heq a,h]; norm_num
      subst a
      exact ho.nz ((rootMultiplicity_pos ho.ne).mp ha)
    rw [ho.order hn,heq]
  refine ⟨fun a => 5*w (p a)/w 0,⟨?_,?_⟩⟩
  · have hz : (0:K) ∈ f.roots.toFinset :=
      (root_mem ho.full_ne).mpr (by rw [ho.order_zero]; decide)
    rw [← Finset.sum_erase_add _ _ hz,ht] at hs
    simp only [div_eq_mul_inv,← Finset.sum_mul,← Finset.mul_sum]
    rw [← div_eq_mul_inv,div_eq_iff hn]
    push_cast at hs
    linear_combination hs
  · intro a ha
    have hh := sqr (p a) ((order a (by omega)).trans ha)
    rw [FiveMixed.deriv ho,mul_assoc 11, second_deriv ho,heq,
      show l.eval a = 0 from (rootMultiplicity_pos ho.ne).mp (by omega),zero_add,← h₀] at hh
    unfold slope at *
    field_simp
    linear_combination hh/37500

end J2.Sixteen400
