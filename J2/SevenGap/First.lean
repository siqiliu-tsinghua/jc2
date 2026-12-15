module

public import J2.SevenGap.Square
public import J2.MomentOrder.Centered
public import J2.Residue.ReadZoom

/-! # The first nonzero moments of the square quotient at an isolated sevenfold point -/

@[expose] public section
noncomputable section
namespace J2.SevenGap
open Polynomial Poles Residue Moment

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q G : Plane K} {f : Polynomial K} {z J v : K} {l i : ℕ}

structure Isolated (l : ℕ) (P Q : Plane K) (f : Polynomial K) (J z : K) : Prop
    extends Poles.Face 3 5 3 2 l P Q f J where
  marked : f.rootMultiplicity z = 7
  simple : ∀ t, t ≠ z → f.rootMultiplicity t ≤ 1

theorem Isolated.early (h : Isolated l P Q f J z) (hl : 0 < l)
    (hi : i < 4) (hv : AtIndex Q (G*P^2) (5*l) 300 i v) : v = 0 := by
  obtain ⟨B,R,hr,rfl⟩ := hv
  by_contra hn
  obtain ⟨t,k,U,W,hk,_,ht,hu,he,hw⟩ := hr.pole (by omega) (by omega : i < 300) hn
  rw [h.second,order_pow h.monic.ne_zero] at ht
  by_cases hz : t = z
  · subst t
    rw [h.marked] at ht
    subst k
    have hx := h.chart h.marked (by decide)
    obtain ⟨A,D,path,_,s⟩ := hx.forced (by decide +kernel) (by decide : Nat.Coprime 2 5) rfl
    obtain ⟨rfl,rfl⟩ := path.trivial hx (by decide)
    have hm : Value (center z Q) (center z (G*P^2)) (5*7) 300 i (entry W i (5*7-1)) :=
      ⟨U,W,hu,he,rfl⟩
    have hd : x K^84 ∣ zoom 2 5 (center z (G*P^2)) := by
      have ha : Bound (inward 2 5) (center z P) (-(↑(42:ℕ):ℤ)) := s.first
      rw [map_mul,map_pow,map_mul,map_pow,zoom_eq ha,mul_pow,← pow_mul]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have := hm.zoom_min hw hk s.ap s.bp s.second hd (by decide)
    omega
  rw [show f.rootMultiplicity t = 1 by have := h.simple t hz;omega] at ht
  subst k
  have hj : PowerSource (center t Q) (center t (G*P^2)) 15 18 2 := by
    rw [map_mul,map_pow]
    exact ⟨_,9,2,dvd_mul_left _ _,rfl,h.source.swap.centered t⟩
  have := hu.power_weight hk he (by omega) hw hj (by decide)
  omega

theorem Isolated.exclude (h : Isolated l P Q f J z) (hl : 0 < l)
    (ht : ∀ j ≤ 2, AtIndex Q (y K^j*P^2) (5*l) 300 4 0) : False := by
  have hx := MomentOrder.centered_test (by omega) (by decide)
    (by rw [h.second]; exact h.monic.pow _) (by rw [h.second,natDegree_pow,h.degree]) ht z
  rw [map_pow] at hx
  refine square (h.translate z) hl ?_ ?_ hx rfl
  · rw [order_comp h.monic.ne_zero (by simp),eval_add,eval_X,eval_C,zero_add,h.marked]
  intro t hn
  rw [order_comp h.monic.ne_zero (by simp),eval_add,eval_X,eval_C]
  exact h.simple _ (by simpa)

end J2.SevenGap
