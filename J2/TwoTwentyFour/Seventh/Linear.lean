module

public import J2.TwoTwentyFour.Seventh.Degrees

/-! # Linear and cubic coefficients in the sextic problem -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFour.Seventh
open Polynomial

variable {K : Type*} [Field K] {h R u T x y : Polynomial K} {n α β κ δ : K}

theorem degree_cancel {j k : ℕ} (hx : x ≠ 0) (hd : x.natDegree = j)
    (he : (x*y).natDegree ≤ j+k) : y.natDegree ≤ k := by
  by_cases hy : y = 0
  · simp [hy]
  rw [natDegree_mul hx hy,hd] at he
  omega

theorem degree2 (x : Polynomial K) (hn : (2:K) ≠ 0) : (2*x).natDegree = x.natDegree := by
  simpa only [map_ofNat] using natDegree_C_mul hn (p := x)

variable [CharZero K]

namespace System

theorem nz (g : System h R u T n α β κ δ) : n ≠ 0 := by
  intro hn
  subst n
  have ha := g.first
  have hb := g.second
  have hc := g.third
  simp only [map_zero,zero_mul,add_zero] at ha
  have hu : u.natDegree = 0 := by
    by_cases hr : R = 0
    · rw [hr,zero_mul,zero_add] at hb
      have ht := congrArg natDegree hb
      rw [← map_ofNat C 16,natDegree_C_mul (by norm_num : (16:K) ≠ 0),natDegree_C,
        natDegree_pow] at ht
      omega
    by_cases he : u = 0
    · rw [he,natDegree_zero]
    have ht := congrArg natDegree ha
    rw [mul_assoc,degree2 _ (by norm_num),natDegree_mul hr he,natDegree_C] at ht
    omega
  have dh := g.hd
  have dt := g.td
  have dr := g.rd
  have hi : (last h R u T 0).natDegree ≤ 5 := by
    simp only [last,map_zero,mul_zero,zero_mul,add_zero]
    compute_degree
    omega
  rw [hc,natDegree_add_eq_left_of_natDegree_lt (by
    rw [natDegree_C_mul g.kn,natDegree_X_pow,natDegree_C]; decide),
    natDegree_C_mul g.kn,natDegree_X_pow] at hi
  contradiction

theorem exact_degrees (g : System h R u T n α β κ δ) :
    R.natDegree = 1 ∧ u.natDegree = 3 := by
  have he : 2*(R*u) = C α-C n*h := by linear_combination g.first
  have hd := congrArg natDegree he
  rw [degree2 _ (by norm_num),natDegree_sub_eq_right_of_natDegree_lt (by
    rw [natDegree_C,natDegree_C_mul g.nz,g.hd]; decide),natDegree_C_mul g.nz,g.hd] at hd
  have hh : (R*u).natDegree ≤ R.natDegree+u.natDegree := natDegree_mul_le
  have hr := g.rd
  have hu := g.ud
  omega

/-- The two origin bounds show that n times the cubic differs from twice
the cube of the linear polynomial by a polynomial of degree at most one. -/
theorem cubic (g : System h R u T n α β κ δ) :
    (C n*u-2*R^3).natDegree ≤ 1 := by
  obtain ⟨hr,hu⟩ := g.exact_degrees
  obtain ⟨M,hm,hh,ht⟩ := g.origin
  have hu' : u ≠ 0 := fun e => by rw [e,natDegree_zero] at hu; contradiction
  have hm' : M ≠ 0 := fun e => by rw [e,natDegree_zero] at hm; contradiction
  have he : (2*u-R*M).natDegree ≤ 1 := by
    have h₁ : C (8:K)*(u*(2*u-R*M)) = C β-R*(T+8*M*u) := by
      rw [map_ofNat]
      linear_combination g.second
    apply degree_cancel hu' hu
    rw [← natDegree_C_mul (by norm_num : (8:K) ≠ 0),h₁]
    exact (natDegree_sub_le ..).trans (max_le (by rw [natDegree_C]; decide)
      (natDegree_mul_le.trans (by omega)))
  have hx : (4*R^2-C n*M).natDegree ≤ 0 := by
    have h₂ : M*(4*R^2-C n*M) =
        4*C α - (4*R*(2*u-R*M)+C n*(4*h+M^2)) := by
      linear_combination 4*g.first
    apply degree_cancel hm' hm
    rw [h₂]
    exact (natDegree_sub_le ..).trans (max_le (by compute_degree; omega)
      ((natDegree_add_le ..).trans (max_le
        (natDegree_mul_le.trans (by
          have : (4*R).natDegree ≤ 1 := by compute_degree; omega
          omega))
        ((natDegree_C_mul_le ..).trans (by omega)))))
  rw [← degree2 _ (by norm_num),
    show 2*(C n*u-2*R^3) = C n*(2*u-R*M)-R*(4*R^2-C n*M) by ring]
  exact (natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans he)
    (natDegree_mul_le.trans (by omega)))

end System

end J2.TwoTwentyFour.Seventh
