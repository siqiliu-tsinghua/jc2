module

public import J2.FourSevens.Entry
public import J2.Cover.Recover
public import J2.PowerTrace.Split
public import J2.Residue.FirstIndex
public import J2.Cluster.Unique

/-! # Summing the four conjugate contributions to the third moment -/

@[expose] public section
noncomputable section
namespace J2.FourSevens
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V G R H : Plane K} {z w v J : K} {f g L : K[X]} {i j q : ℕ}

open scoped Classical

structure Fan (P Q : Plane K) (f L : K[X]) (J : K) : Prop extends
    Face 2 3 4 3 28 P Q f J where
  orbit : Orbits f L 4 0
  masses : Opposite.masses L = [7]
  leftChar : Cover.Character 3 4 0 P
  rightChar : Cover.Character 3 4 0 Q

namespace Fan

variable (h : Fan P Q f L J)
include h

theorem before (hi : i < 4) (hv : AtIndex P (G*Q) 56 32 i v) : v = 0 := by
  obtain ⟨a,ha,ht,hs⟩ := h.orbit.one_class h.masses
  obtain ⟨w,he,hw⟩ := AtIndex.root_sum (r := 2) (m := 28) hv
    (c := 1) (by rw [map_one,one_mul,h.first]) one_ne_zero h.monic h.degree
    (by decide) (by decide) (by omega)
  rw [← he]
  apply Finset.sum_eq_zero
  intro z hz
  have h₀ := (GD.root_mem h.monic.ne_zero).mp hz
  have hn : z ≠ 0 := by rintro rfl; rw [h.orbit.order_zero] at h₀; contradiction
  have hz' : f.rootMultiplicity z = 7 := by
    rw [h.orbit.order hn,hs z hn h₀,← h.orbit.order ha,ht]
  have hv' := hw z ((rootMultiplicity_pos h.monic.ne_zero).mp h₀)
  rw [hz',map_mul] at hv'
  exact early (h.chart hz' (by decide)) hv' hi

theorem third (hv : AtIndex P (y K^3*Q) 56 32 4 v) : v ≠ 0 := by
  rintro rfl
  obtain ⟨z,hz,ht,hw⟩ := AtIndex.recover_one (r := 2) (m := 28) hv
    h.first h.monic h.degree (by decide) (by decide) (by decide) h.leftChar
    (h.rightChar.weight (by decide) 3) (a := 3) (by decide) (by decide)
    h.orbit h.masses
  rw [map_mul] at hw
  exact seven (h.chart ht (by decide)) (by simp [border_center,hz]) hw rfl

end Fan

omit [CharZero K] [IsAlgClosed K] in
theorem read (t : Tie P Q 2 3 28 1 4) (hj : j ≤ 6) (hq : q+29+j = 4*i)
    (hv : Value P (y K^j*Q) 56 100 i v) :
    AtIndex (focus 1 4 56 P) (y K^j*focus 1 4 84 Q) 56 32 q v := by
  rw [← pow_one Q] at hv
  have hh := hv.weighted_child (by decide) t.ap t.bp t.first t.second
    (j := q) (by omega) (M := 32) (by omega)
  rwa [pow_one] at hh

theorem leading (h : Chart P Q 2 3 8 1 28) (hp : Parent P 2 8 4)
    (hi : i ≤ 9) (hj : j ≤ 6) (hv : Value P (y K^j*Q) 56 100 i v) :
    (4*i < 33+j → v = 0) ∧ (j = 3 → i = 9 → v ≠ 0) := by
  obtain ⟨H,L,t,u,g,_,ho,hl⟩ := unique_split h hp (by decide)
    (show live 2 3 8 1 4 0 1 28 = [⟨1,4,4,3,0,[7]⟩] by decide +kernel) (by decide)
  obtain ⟨α,β,j₀,hα,hβ,hf⟩ := h.split_coordinates t u g
  have hub : Fan _ _ _ _ _ := ⟨hf,ho,hl,
    (t.first.focus_character t.bp (by decide) (by decide)).scale _,
    (t.second.focus_character t.bp (by decide) (by decide)).scale _⟩
  constructor
  · intro hm
    by_cases he : 4*i < 29+j
    · have hq : Bound (inward 1 4) (y K^j*Q) (-((↑(1:ℕ):ℤ)*↑(j+84:ℕ))) := by
        exact ((((bound_y _ _).pow _).mul t.second).mono (by rw [inward_one]; omega))
      exact hv.early (by decide) t.ap t.bp t.first hq (by omega) (by omega)
    have he' := (read t hj (q := 4*i-(29+j)) (by omega) hv).scale hα β
    rw [mul_left_comm (MvPolynomial.C β)] at he'
    exact (mul_eq_zero.mp (hub.before (by omega) he')).resolve_left (div_ne_zero hβ hα)
  · rintro rfl rfl
    have he := (read t hj (q := 4) rfl hv).scale hα β
    rw [mul_left_comm (MvPolynomial.C β)] at he
    exact right_ne_zero_of_mul (hub.third he)

end J2.FourSevens
