module

public import J2.AxisEight.Squares

/-! # The fourth and fifth companions of a translated cubic -/

@[expose] public section
noncomputable section
namespace J2.AxisEight
open Polynomial Residue IntegralAxis

variable {K : Type*} [Field K] {P Q U V W Z T : Plane K} {J j k z a u v w c e : K}
    {A B F G H I M N D E R L p q f g h b d r s t : K[X]} {i l m n : ℕ}

def companion4 (k u v : K) : K[X] :=
  C 9*(X+C k)^4 + (C (12*u)*(X+C k)^2+C (12*v)*(X+C k)+C (2*u^2))

def companion5 (k u v : K) : K[X] :=
  C 9*(X+C k)^5 +
    (C (15*u)*(X+C k)^3+C (15*v)*(X+C k)^2+C (5*u^2)*(X+C k)+C (10*v*u))

theorem br_four (k u v : K) :
    br 3 4 (cube k u v) (companion4 k u v) =
      C (60*v*u)*(X+C k)+C (36*v^2-8*u^3) := by
  norm_num [br,cube,companion4,derivative_pow,derivative_mul,map_ofNat]
  ring

theorem br_five (k u v : K) :
    br 3 5 (cube k u v) (companion5 k u v) =
      C (90*v^2-10*u^3)*(X+C k)+C (-35*v*u^2) := by
  norm_num [br,cube,companion5,derivative_pow,derivative_mul,map_ofNat]
  ring

theorem linear_br {p q : K} (he : C p*(X+C k)+C q = C J) : p = 0 := by
  have ht := congrArg derivative he
  simpa using ht

variable [CharZero K]

theorem cube_four (hf : f = C a*cube k u v) (ha : a ≠ 0) (hu : u ≠ 0)
    (hd : f.natDegree = 3) (hg : br 3 4 f g = 0) : g = 0 := by
  have ht : (companion4 k u v).natDegree = 4 := by
    rw [companion4,natDegree_add_eq_left_of_natDegree_lt _] <;>
      rw [natDegree_C_mul (by norm_num),natDegree_pow,natDegree_X_add_C]
    compute_degree!
  rw [hf,br_factor] at hg
  apply vanish (by decide) (by decide) (degree_scaled ha hf hd) ht _ _
    ((mul_eq_zero.mp hg).resolve_left (C_ne_zero.mpr ha))
  · rw [br_four]
    compute_degree!
  rw [br_four]
  intro he
  have hv := linear_br (he.trans (map_zero C).symm)
  have hz : v = 0 := by simpa [hu] using hv
  simp [hz,hu] at he

theorem cube_five (hf : f = C a*cube k u v) (ha : a ≠ 0)
    (hd : f.natDegree = 3) (hg : br 3 5 f g = C J) (hn : J ≠ 0)
    (h₀ : g.eval 0 = 0) :
    9*v^2 = u^3 ∧ 9*k^5+15*u*k^3+15*v*k^2+5*u^2*k+10*v*u = 0 := by
  have ht : (companion5 k u v).natDegree = 5 := by
    rw [companion5,natDegree_add_eq_left_of_natDegree_lt _] <;>
      rw [natDegree_C_mul (by norm_num),natDegree_pow,natDegree_X_add_C]
    compute_degree!
  have hh : (br 3 5 f (companion5 k u v)).natDegree ≤ 3-2 := by
    rw [hf,br_factor,br_five]
    compute_degree!
  obtain ⟨b,hb⟩ := rigid (by decide) (by decide) hd ht hh (g := g) (by
    rw [hg,natDegree_C];decide)
  rw [hb,br_scale,hf,br_factor,br_five] at hg
  have hb' : b ≠ 0 := by
    intro he
    simp [he] at hg
    exact hn (C_eq_zero.mp hg.symm)
  have h₁ := congrArg derivative hg
  have h₂ : 90*v^2-10*u^3 = 0 := by
    simp only [derivative_C_mul,map_add,derivative_X,derivative_C,add_zero,mul_one] at h₁
    exact C_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left (C_ne_zero.mpr hb'))).resolve_left (C_ne_zero.mpr ha))
  refine ⟨?_,?_⟩
  · linear_combination h₂/10
  rw [hb,eval_mul,eval_C] at h₀
  simpa [companion5,add_assoc] using (mul_eq_zero.mp h₀).resolve_left hb'

end J2.AxisEight
