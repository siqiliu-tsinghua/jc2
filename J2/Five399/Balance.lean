module

public import J2.Five399.Moment

/-! # Passing the weighted moment to the positions of the quintuple orbits -/

@[expose] public section
noncomputable section
namespace J2.Five399
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD
open scoped Classical

variable {w t e x₁ x₂ r s : K}

variable [CharZero K] [IsAlgClosed K]

structure Balance (f l : K[X]) (g : K → K) (J : K) : Prop where
  sum : (∑ a ∈ l.roots.toFinset, g a) = 0
  light : ∀ a ∈ l.roots.toFinset, l.rootMultiplicity a ≠ 5 → g a = 0
  heavy : ∀ a, l.rootMultiplicity a = 5 → ∃ z, z^4 = a ∧
    4*(g a)^4*amplitude f 5 z = -(2*J)*a^2

theorem balance (h : Data 2 3 7 3 49 11 P Q R f J) (hs : Orders f)
    (ho : Orbits f l 4 1)
    (hp : Cover.Character 7 4 14 P) (hq : Cover.Character 7 4 21 Q) :
    ∃ g, Balance f l g J := by
  have hb : border P = C 1*f^2 := by simpa using h.first
  obtain ⟨w,he,hr⟩ := (moment h hs).root_sum hb one_ne_zero h.monic h.degree
    (by decide) (by decide) (by decide)
  have get (z : K) (hz : 0 < f.rootMultiplicity z) :=
    hr z ((rootMultiplicity_pos h.monic.ne_zero).mp hz)
  have small (z : K) (hz : 0 < f.rootMultiplicity z) (hn : f.rootMultiplicity z ≠ 5) :
      w z = 0 := light h (by decide) hz ((hs z).resolve_left hn) (get z hz)
  have agree (z : K) (hz : z ∈ f.roots.toFinset) (v : K) (hv : v ∈ f.roots.toFinset)
      (heq : v^4 = z^4) : w z = w v := by
    by_cases hz' : z = 0
    · subst z
      have : v = 0 := by simpa using heq
      rw [this]
    have hv' : v ≠ 0 := fun h => pow_ne_zero 4 hz' (by rw [← heq,h]; norm_num)
    have ht : f.rootMultiplicity v = f.rootMultiplicity z := by
      rw [ho.order hz',ho.order hv',heq]
    have hj := (root_mem ho.full_ne).mp hz
    have hv₁ := get v ((root_mem ho.full_ne).mp hv)
    rw [ht] at hv₁
    exact Cover.agree hp (hq.weight (by decide) 2) (by decide) (a := 3) (by decide) (by decide)
      (by omega) (by decide) hz' heq (get z hj) hv₁
  obtain ⟨p,heq,_,ht⟩ := ho.representatives agree
  have order (a : K) (ha : 0 < l.rootMultiplicity a) :
      f.rootMultiplicity (p a) = l.rootMultiplicity a := by
    have hn : p a ≠ 0 := by
      intro he
      have : a = 0 := by rw [← heq a,he]; norm_num
      subst a
      exact ho.nz ((rootMultiplicity_pos ho.ne).mp ha)
    rw [ho.order hn,heq]
  refine ⟨fun a => w (p a),?_,?_,?_⟩
  · have hz : (0:K) ∈ f.roots.toFinset :=
      (root_mem ho.full_ne).mpr (by rw [ho.order_zero]; decide)
    rw [← Finset.sum_erase_add _ _ hz,ht,small 0 ((root_mem ho.full_ne).mp hz)
      (by rw [ho.order_zero]; decide),add_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (by norm_num)
  · intro a ha hn
    have hx := (root_mem ho.ne).mp ha
    exact small _ (by rw [order a hx]; exact hx) ((order a hx).trans_ne hn)
  intro a ha
  obtain ⟨T,S,hu,_⟩ := prepared (by rw [h.first]; exact h.monic.pow 2)
    (by rw [h.first,natDegree_pow,h.degree]) (by decide : 0 < 2*49) (by decide : 0 < 128) Q
  have hv : AtIndex P Q 98 128 8 (entry S 8 97) := ⟨_,_,hu,rfl⟩
  obtain ⟨w',_,hs'⟩ := hv.root_sum hb one_ne_zero h.monic h.degree (by decide) (by decide) (by decide)
  have hz := (order a (by omega)).trans ha
  have hx := hs' (p a) ((rootMultiplicity_pos ho.full_ne).mp (by omega))
  have hg := get (p a) (by omega)
  rw [hz] at hx hg
  have hw := (h.chart hz (by decide)).weight_value (by decide +kernel)
    (by decide : Nat.Coprime 4 3) rfl rfl (by decide) hx hg
  rw [map_pow,border_y,eval_pow,eval_X] at hw
  refine ⟨p a,heq a,?_⟩
  rw [hw]
  linear_combination (p a)^8*fourth h hz hx + (2*J)*(a+(p a)^4)*(-heq a)

end J2.Five399
