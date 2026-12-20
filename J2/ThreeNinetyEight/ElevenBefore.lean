module

public import J2.ThreeNinetyEight.ElevenLeading

/-! # Propagation when the first local residue vanishes -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight.ExtraEleven
open Polynomial Residue Poles Minors

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q B H U V W G : Plane K} {f A Y Z : K[X]} {J z t w a b θ Λ μ ν : K}
    {M : ℕ → K[X]} {i j k h p N : ℕ}

omit [CharZero K] [IsAlgClosed K]

abbrev Mark (P Q G : Plane K) (i : ℕ) (v : K) := AtIndex P (G*Q) 66 1024 i v

theorem mark {R : K[X]} (e : Hankel.Read P (G*Q) B 66 1024 R) (i : ℕ) :
    Mark P Q G i (R.coeff i) := by
  obtain ⟨S,h,rfl⟩ := e
  exact ⟨B,S,h,(slice_coeff ..).symm⟩

theorem Input.read_leading (s : Input P Q B f J M) (hm : Before M i) (hg : Rank G j)
    (hj : j ≤ 22) (hz : ∀ k < j, (M k).coeff i = 0) :
    Mark P Q G i ((M j).coeff i) := by
  have he : Low G 23 := hg.bound.mono (by omega)
  have ht := weighted_plane (d := 22) (F := fun a => M a.val)
    (fun a => s.tab _ (by omega)) he
  have hx := mark ht i
  rw [finsetSum_coeff, Finset.sum_eq_single_of_mem (⟨j,by omega⟩ : Fin 23)
    (Finset.mem_univ _)] at hx
  · change Mark P Q G i ((slice G j*M j).coeff i) at hx
    obtain ⟨R,hr⟩ := hm j hj
    rw [hr,mul_left_comm] at hx
    rw [hr]
    have h₁ := coeff_X_pow_mul R i 0
    have h₂ := coeff_X_pow_mul (slice G j*R) i 0
    simp only [zero_add,coeff_zero_eq_eval_zero,eval_mul,slice_border,hg.top,one_mul] at h₁ h₂
    rwa [h₂,← h₁] at hx
  intro a _ ha
  have hn : a.val ≠ j := fun h => ha (Fin.ext h)
  rcases hn.lt_or_gt with hl|hl
  · obtain ⟨R,hr⟩ := hm _ (by omega : a.val ≤ 22)
    have hh := hz _ hl
    rw [hr] at hh ⊢
    rw [mul_left_comm]
    have h₁ := coeff_X_pow_mul R i 0
    have h₂ := coeff_X_pow_mul (slice G a.val*R) i 0
    simp only [zero_add,coeff_zero_eq_eval_zero,eval_mul] at h₁ h₂
    rw [h₂,← h₁,hh,mul_zero]
  rw [hg.bound.slice_zero (by omega),zero_mul,coeff_zero]

theorem Input.advance (s : Input P Q B f J M) (hg : Rank G 4)
    (hm : Before M i) (hi : i ≤ 16) (hp : 4*p ≤ 12) (hl : 33+4*p < 3*i)
    (h : ∀ j v, Mark P Q (y K^j*G^p) i v → v = 0) : Before M (i+1) := by
  have hv (j : ℕ) (hj : j ≤ 22) : (M j).coeff i = 0 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hn : j < 4*p
      · exact s.small hi hm (by omega) (by omega)
      have he := hg.weight (j-4*p) p
      rw [Nat.sub_add_cancel (by omega : 4*p ≤ j)] at he
      exact h _ _ (s.read_leading hm he hj (fun k hk => ih k hk (by omega)))
  intro j hj
  apply X_pow_dvd_iff.mpr
  intro k hk
  by_cases hn : k = i
  · exact hn ▸ hv j hj
  exact X_pow_dvd_iff.mp (hm j hj) k (by omega)

theorem Input.degenerate (s : Input P Q B f J M) (hg : Rank G 4)
    (h₀ : ∀ j i v, i ≤ 12 → Mark P Q (y K^j) i v → v = 0)
    (h₁ : ∀ j v, Mark P Q (y K^j*G^1) 13 v → v = 0)
    (h₂ : ∀ j i v, i ≤ 15 → Mark P Q (y K^j*G^2) i v → v = 0) :
    Mark P Q (y K^0*G^1) 14 0 ∧ Mark P Q (y K^2*G^2) 16 0 := by
  have b : Before M 13 := fun j hj => X_pow_dvd_iff.mpr fun i hi =>
    h₀ j i _ (by omega) (mark (s.tab j hj) i)
  have b' := s.advance hg b (by decide) (p := 1) (by decide) (by decide) h₁
  constructor
  · have ht := s.read_leading b' (hg.weight 0 1) (by decide)
      (fun k hk => s.small (by decide) b' (by omega) (by omega))
    rwa [s.small (by decide) b' (by decide : 0+4*1 ≤ 11) (by decide)] at ht
  have c := s.advance hg b' (by decide) (p := 2) (by decide) (by decide)
    (fun j => fun v => h₂ j _ v (by decide))
  have d := s.advance hg c (by decide) (p := 2) (by decide) (by decide)
    (fun j => fun v => h₂ j _ v (by decide))
  have ht := s.read_leading d (hg.weight 2 2) (by decide)
    (fun k hk => s.small (by decide) d (by omega) (by omega))
  rwa [s.small (by decide) d (by decide : 2+4*2 ≤ 11) (by decide)] at ht

end J2.ThreeNinetyEight.ExtraEleven
