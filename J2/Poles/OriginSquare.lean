module

public import J2.Poles.LinearOrbit

/-! # Noncancellation of half-integral simple residues on one orbit and the origin -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {f L : Polynomial K}
  {v : K → K} {s : Finset K} {t z A B : K} {b : ℕ}

omit [CharZero K] in
theorem sign_sum (hs : ∀ z ∈ s, (v z)^2 = t^2) :
    ∃ n : ℤ, (∑ z ∈ s, v z) = n*t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨n,hn⟩ := ih (fun z hz => hs z (Finset.mem_insert_of_mem hz))
    rw [Finset.sum_insert ha,hn]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs a (by simp)) with h|h
    · exact ⟨n+1,by rw [h,Int.cast_add,Int.cast_one]; ring⟩
    exact ⟨n-1,by rw [h,Int.cast_sub,Int.cast_one]; ring⟩

/-- The ratio of the squared amplitudes at the origin and away from it
is a negative integer. It cannot be the square of a signed count. -/
theorem origin_square_ne (h₀ : (0:K) ∈ s) (hp : 0 < b) (hn : B ≠ 0)
    (hz : A*(v 0)^2 = B) (hs : ∀ z ∈ s, z ≠ 0 → A*(v z)^2*(-(b:K))^3 = B) :
    (∑ z ∈ s, v z) ≠ 0 := by
  classical
  rw [← Finset.sum_erase_add _ _ h₀]
  intro h
  rcases (s.erase 0).eq_empty_or_nonempty with he | ⟨t,ht⟩
  · rw [he,Finset.sum_empty,zero_add] at h
    exact hn (by rw [← hz,h]; ring)
  have hu := hs t (Finset.mem_erase.mp ht).2 (Finset.mem_erase.mp ht).1
  have ha : A ≠ 0 := fun he => hn (by rw [← hz,he,zero_mul])
  have hb : (-(b:K))^3 ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne'))
  obtain ⟨n,he⟩ := sign_sum (t := v t) (v := v) (s := s.erase 0) (by
    intro z hz
    exact mul_left_cancel₀ ha (mul_right_cancel₀ hb
      ((hs z (Finset.mem_erase.mp hz).2 (Finset.mem_erase.mp hz).1).trans hu.symm)))
  rw [he,add_comm] at h
  rw [eq_neg_of_add_eq_zero_left h,neg_sq,mul_pow,mul_left_comm] at hz
  have hne : A*(v t)^2 ≠ 0 := fun he => hn (by rw [← hu,he,zero_mul])
  have hh : (n:K)^2 = (-(b:K))^3 := mul_right_cancel₀ hne (by rw [hz,mul_comm,hu])
  have ht' : n^2 = (-(b:ℤ))^3 := by exact_mod_cast hh
  have := sq_nonneg n
  have : 0 < (b:ℤ)^3 := pow_pos (by omega) _
  rw [show (-(b:ℤ))^3 = -(b:ℤ)^3 by ring] at ht'
  omega

open scoped Classical in
theorem Orbits.square_nonzero (h : Orbits f L b 1) (hl : L.natDegree ≤ 1)
    (hn : B ≠ 0) (hv : ∀ z, f.IsRoot z → A*(v z)^2*(eval z (derivative f))^3 = B) :
    (∑ z ∈ f.roots.toFinset, v z) ≠ 0 := by
  obtain ⟨h₀,h₁⟩ := h.derivative_value hl
  have he : f.IsRoot 0 := by simp [IsRoot,h.split]
  refine origin_square_ne (A := A*(L.eval 0)^3)
    (by rw [Multiset.mem_toFinset,mem_roots h.full_ne]; exact he) h.pp hn ?_ ?_
  · rw [mul_right_comm,← h₀]
    exact hv 0 he
  intro z hz hne
  rw [Multiset.mem_toFinset,mem_roots h.full_ne] at hz
  have hh := hv z hz
  rw [h₁ _ hz hne] at hh
  linear_combination hh

end J2
