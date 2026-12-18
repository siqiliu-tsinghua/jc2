module

public import J2.Orbit360.Profile
public import J2.Good.Dilation
public import J2.Residue.Dilate

/-! # Independent changes of the radial and angular scales -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q E G U L A : Plane K} {F f D : K[X]}
    {J γ δ ρ η a b c s z : K} {u : Finset K} {v : K → K}
    {i j k l m n p q r : ℕ}
open ClockReduction
open scoped Classical

theorem scale_power (P : Plane K) (s ρ η : K) (n : ℕ) :
    dilate ρ η s P ^ n = dilate ρ η (s^n) (P^n) := by
  rw [dilate,dilate,mul_pow,map_pow,map_pow]

theorem Ratio.scale (h : Ratio P Q U r i) (ρ η : K) (he : a*b = c) :
    Ratio (dilate ρ η a P) (dilate ρ η c Q) (dilate ρ η b U) r i := by
  intro n hn k hk
  rw [scale_product he,entry_dilate,h n hn k hk,entry_dilate]

theorem scale_bracket (P Q : Plane K) (ρ η a b : K) (i j : ℕ) :
    bracket 12 16 3 (entry (dilate ρ η a P)) (entry (dilate ρ η b Q)) i j =
      a*b*(ρ^i*η^j)*bracket 12 16 3 (entry P) (entry Q) i j := by
  rw [bracket,bracket,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hi : ρ^i = ρ^k * ρ^(i-k) := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  have hj : η^j = η^l * η^(j-l) := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hl))]
  rw [entry_dilate,entry_dilate,hi,hj]
  ring

theorem Core.scale (h : Core E G U L A J) (ρ η s : K) :
    Core (dilate ρ η (s^3) E) (dilate ρ η (s^4) G) (dilate ρ η s U)
      (dilate ρ η (s^2) L) (dilate ρ η (s^2) A) (s^7*η^9*J) := by
  refine ⟨fun n k hk => ?_,fun n k hk => ?_,fun n k => ?_,h.first.scale _ _ (by ring),
    ?_,?_,?_⟩
  · rw [entry_dilate,h.left _ _ hk,mul_zero]
  · rw [entry_dilate,h.right _ _ hk,mul_zero]
  · rw [scale_bracket,h.jac]
    split
    · rename_i hx
      obtain ⟨rfl,rfl⟩ := hx
      ring
    rw [mul_zero]
  · rw [scale_power,scale_power]
    exact h.square.scale _ _ (by ring)
  · rw [scale_power]
    exact h.inverse.scale _ _ (by ring)
  rw [entry_dilate,entry_dilate]
  linear_combination s^2*(ρ^4*η^5)*h.final

theorem mean_scale (F D : K[X]) (ρ η s : K) :
    mean (C s*Good.dilate ρ F) (C η*Good.dilate ρ D) =
      C (s^3*η)*Good.dilate ρ (mean F D) := by
  simp only [mean,derivative_C_mul,Good.derivative_dilate,map_mul,map_pow,map_sub,map_add,
    map_ofNat,Good.dilate_X]
  ring

theorem Profile.scale (h : Profile E G U L A J F D) (ρ η s : K) :
    Profile (dilate ρ η (s^3) E) (dilate ρ η (s^4) G) (dilate ρ η s U)
      (dilate ρ η (s^2) L) (dilate ρ η (s^2) A) (s^7*η^9*J)
      (C s*Good.dilate ρ F) (C η*Good.dilate ρ D) := by
  refine ⟨h.toCore.scale _ _ _,fun n => ?_,fun n => ?_,fun n => ?_,?_,fun n hn => ?_⟩
  · rw [entry_dilate,h.firstColumn,mul_pow,← map_pow,← map_pow,coeff_C_mul,Good.coeff_dilate]
    ring
  · rw [entry_dilate,h.secondColumn,mul_pow,← map_pow,← map_pow,coeff_C_mul,Good.coeff_dilate]
    ring
  · rw [entry_dilate,h.variation,mean_scale,coeff_C_mul,Good.coeff_dilate]
    ring
  · rw [coeff_C_mul,Good.coeff_dilate,h.short,zero_mul,mul_zero]
  rw [scale_power,scale_power,entry_dilate,entry_dilate,h.diagonal n hn]
  ring

end J2.Orbit360
