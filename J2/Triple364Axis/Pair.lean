module

public import J2.Triple364Axis.Sites

/-! # The degree eight test and the opposite residues of two fourfold orbits -/

@[expose] public section
noncomputable section
namespace J2.Triple364Axis
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {P Q R H G U V : Plane K}
    {A B T f g F S : K[X]} {a b z u v w J : K} {m i j n k : ℕ}
variable {c t x y₁ x₁ x₂ x₃ A₀ B₀ D₀ : K} {L : K[X]}
open RatioMoment GD

def probe (a b : K) := heavy a b*X^2

omit [CharZero K] in
theorem char_probe (hq : Cover.Character 7 3 28 Q) (a b : K) :
    Cover.Character 7 3 42 (vertical (probe a b)*Q) := by
  have hh := hq.weight (by decide) 2
  intro t ht
  have ha := hh t ht
  unfold dilate at *
  rw [probe,map_mul (vertical : K[X] →ₐ[K] Plane K),mul_assoc,map_pow (vertical : K[X] →ₐ[K] Plane K),vertical_X,map_mul,mul_left_comm]
  have hc : subst (MvPolynomial.C t*x K) (MvPolynomial.C (t^7)*y K) (vertical (heavy a b)) =
      vertical (heavy a b) := by
    have h₁ : (t^7)^3 = 1 := by rw [← pow_mul,mul_comm,pow_mul,ht,one_pow]
    have ht' : (MvPolynomial.C (t^7)*y K)^3 = y K^3 := by
      rw [mul_pow,← map_pow,h₁,map_one,one_mul]
    simp only [heavy,map_mul,map_sub,map_pow (vertical : K[X] →ₐ[K] Plane K),vertical_X,vertical_C,
      map_pow (subst _ _),subst_y,subst_C,ht']
  rw [hc,ha]

def reading (P Q : Plane K) (a b z v : K) :=
  Value (center z P) (center z (vertical (probe a b)*Q)) 12 128 10 v

variable [IsAlgClosed K]

theorem Setup.pair (h : Setup P Q f L J) (s : Sites f L a b c) :
    ∃ z t v : K, z^3 = a ∧ t^3 = b ∧ f.rootMultiplicity z = 4 ∧ f.rootMultiplicity t = 4 ∧
      reading P Q a b z v ∧ reading P Q b a t (-v) := by
  have he : border P = C 1*f^3 := by rw [h.first,map_one,one_mul]
  have hp : (probe a b).natDegree ≤ 8 := by unfold probe heavy; compute_degree
  have htest := h.tests.test (N := 128) (i := 10) (by decide) h.before_ten hp (by decide)
  obtain ⟨w,hs,hw⟩ := htest.root_sum he one_ne_zero h.monic h.degree (by decide) (by decide) (by decide)
  have hu (z : K) (hz : z ∈ f.roots.toFinset) := (rootMultiplicity_pos h.monic.ne_zero).mp
    ((root_mem h.monic.ne_zero).mp hz)
  have simple (z : K) (hz : z ∈ f.roots.toFinset) (ho : f.rootMultiplicity z = 1) : w z = 0 := by
    have hh := hw z (hu z hz)
    rw [ho,map_mul] at hh
    exact h.light (by decide) hh
  have h₀ : (0:K) ∈ f.roots.toFinset := by rw [root_mem h.monic.ne_zero,h.orbit.order_zero]; decide
  have ha (z : K) (hz : z ∈ f.roots.toFinset) (t : K) (ht : t ∈ f.roots.toFinset)
      (hx : t^3 = z^3) : w z = w t := by
    by_cases hn : z = 0
    · rw [hn] at hx
      rw [hn,show t = 0 by simpa using hx]
    have hn' : t ≠ 0 := fun hh => pow_ne_zero 3 hn (by rw [← hx,hh]; simp)
    have hg : f.rootMultiplicity t = f.rootMultiplicity z := by
      rw [h.orbit.order hn',h.orbit.order hn,hx]
    have ht' := hw t (hu t ht)
    rw [hg] at ht'
    exact Cover.agree h.cp (char_probe h.cq a b) (by decide)
      (a := 1) (by decide) (by decide) (Nat.mul_pos (by decide) ((root_mem h.monic.ne_zero).mp hz))
      (by decide) hn hx (hw _ (hu z hz)) ht'
  obtain ⟨g,hg,hm,hs₀⟩ := h.orbit.representatives ha
  rw [← Finset.add_sum_erase _ _ h₀,simple _ h₀ h.orbit.order_zero,zero_add,hs₀] at hs
  have order (t : K) (ht : t ∈ L.roots.toFinset) :
      f.rootMultiplicity (g t) = L.rootMultiplicity t := by
    have hn : g t ≠ 0 := by
      intro hx
      apply h.orbit.nz
      have hv := (rootMultiplicity_pos h.orbit.ne).mp ((root_mem h.orbit.ne).mp ht)
      rwa [← hg t,hx,zero_pow (by decide : 3 ≠ 0)] at hv
    rw [h.orbit.order hn,hg]
  have hsum : ∑ t ∈ group L 4, w (g t) = 0 := by
    rw [← (mul_eq_zero.mp hs).resolve_left (by norm_num)]
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro t ht hn
    have hh := (Opposite.masses_mem L).mpr ⟨t,ht,rfl⟩
    simp [h.orders_four] at hh
    rw [mem_group (by decide)] at hn
    exact simple _ (hm _ ht) ((order t ht).trans (by omega))
  have read (t : K) (ht : t ∈ group L 4) :
      f.rootMultiplicity (g t) = 4 ∧ reading P Q a b (g t) (w (g t)) := by
    obtain ⟨ht,hr⟩ := Finset.mem_filter.mp ht
    have hh := (order t ht).trans hr
    have hx := hw (g t) (hu _ (hm t ht))
    rw [hh] at hx
    exact ⟨hh,hx⟩
  obtain ⟨ha,va⟩ := read a (by simp [s.pair])
  obtain ⟨hb,vb⟩ := read b (by simp [s.pair])
  simp [s.pair,s.ab] at hsum
  refine ⟨g a,g b,_,hg a,hg b,ha,hb,va,?_⟩
  rw [show -w (g a) = w (g b) by linear_combination -hsum]
  unfold reading probe heavy
  rw [mul_comm (X^3-C b)]
  exact vb

end J2.Triple364Axis
