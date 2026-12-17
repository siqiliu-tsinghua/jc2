module

public import J2.Seven345.Rows
public import J2.Poles.SwapPower
public import J2.RatioMoment.Table
public import J2.Residue.SwitchedDelay
public import J2.Residue.Mirror

/-! # Opposite cubic-root amplitudes before the horizontal degrees are bounded -/

@[expose] public section
noncomputable section
namespace J2.Seven345
open Polynomial Residue Poles SevenPair TwoTwentyEight MomentOrder
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q A B R : Plane K} {f : K[X]} {J : K} {i j : ℕ}

structure Input (P Q R : Plane K) (f : K[X]) (J : K) : Prop extends
    Data 3 5 3 2 18 4 P Q R f J where
  leftRoot : f.rootMultiplicity 0 = 7
  rightRoot : f.rootMultiplicity 1 = 7
  simple : ∀ z, z ≠ 0 → z ≠ 1 → f.rootMultiplicity z ≤ 1

namespace Input
variable (h : Input P Q R f J)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem ends : TwoEnds 18 P Q f J :=
  ⟨h.toFace,h.leftRoot,h.rightRoot,h.table.monic.bound,
    h.table.second.axis_of_level (by decide),h.simple⟩

theorem window : RatioMoment.Control Q (P^2) 90 15 18 := by
  obtain ⟨S,hs⟩ := h.swap_table (by decide) (by decide) 1
  rw [pow_one] at hs
  simpa using RatioMoment.of_table hs (by decide) (by decide) h.source.swap (by decide)
    (E' := 345) (F' := 207) rfl rfl (by decide) (by decide : 0 < 1) 2

theorem quiet (hi : i < 4) : Quiet Q (P^2) 128 i := by
  have hw := h.window
  refine hw.quiet (by omega) ?_
  intro l hl _
  refine ⟨fun _ => 0,0,by simp,.inl rfl,?_⟩
  intro t ht d v _ hv
  have hn := (GD.root_mem hw.monic.ne_zero).mp ht
  rw [h.second,order_pow h.monic.ne_zero] at hn hv
  rw [map_pow] at hv
  by_cases hh : ∃ ε, EndPoint t ε
  · obtain ⟨ε,he⟩ := hh
    have hz := h.ends.order he
    rw [hz] at hv
    exact (h.chart hz (by decide)).switched_early (by decide +kernel)
      (by decide : Nat.Coprime 2 5) rfl hv (by omega) (by decide)
  have hm := h.simple t (fun e => hh ⟨_,.inl ⟨e,rfl⟩⟩) (fun e => hh ⟨_,.inr ⟨e,rfl⟩⟩)
  rw [show f.rootMultiplicity t = 1 by omega] at hv
  obtain ⟨_,_,hr,hb,he⟩ := hv
  by_contra hne
  have hp : PowerSource (center t Q) (y K^d*center t P^2) 15 18 2 :=
    ⟨center t P,9,2,dvd_mul_left _ _,rfl,h.source.swap.centered t⟩
  have := hr.power_weight (by decide) hb (by omega) (he.trans_ne hne) hp (by decide)
  omega

theorem low (hj : j ≤ 4) :
    ∃ W, Poly Q (y K^j*P^2) 90 W ∧ W.coeff 4 = 0 := by
  have hw := h.window
  obtain ⟨T,ht⟩ := h.swap_table (by decide) (by decide) 2
  obtain ⟨U,hu⟩ := moment_table ht (by decide) (by decide) j
  refine ⟨_,hu.poly,?_⟩
  obtain ⟨D,V,hd,hv⟩ := hw.vanish (d := j) (by decide : 4 < 128) (fun _ => h.quiet)
    (by omega)
  have hb := hd.border_of_degree (by decide) hw.monic hw.degree one_ne_zero (by simp)
  have he := x_dvd_entry ((hu.forward 128).unique hd hb.symm) (by decide : 4 < 128) 89
  rw [entry_sub,sub_eq_zero] at he
  rw [slice_coeff,he]
  exact hv

theorem opposite (s : Clearance 18 P Q A B) :
    entry (atPoint 0 (-1) A) 4 3 = -entry (atPoint 1 1 A) 4 3 := by
  obtain ⟨L,hl⟩ := s.proper h.ends (h.low (j := 0) (by decide))
  rw [pow_zero,one_mul] at hl
  have h₃ := SevenPair.lower_degree hl
    (fun _ hj => s.proper h.ends (h.low (by omega)))
  have hl' : (coeffX A 4-span K^6*L).natDegree ≤ 6 := by
    by_cases he : coeffX A 4-span K^6*L = 0
    · simp [he]
    obtain ⟨V,hv⟩ := s.proper h.ends (h.low (j := 4) le_rfl)
    let f := coeffX A 4-span K^6*L
    have hd : (X^4*f).natDegree = 4+f.natDegree := by
      rw [natDegree_mul (pow_ne_zero _ X_ne_zero) he,natDegree_X_pow]
    have heq : X^4*f = X^4*coeffX A 4-span K^6*V := by
      apply sub_eq_zero.mp
      apply eq_zero_of_dvd_of_natDegree_lt (show span K^6 ∣ _ from
        ⟨V-X^4*L,by unfold f; ring⟩)
      rw [natDegree_pow,span_degree]
      exact lt_of_le_of_lt (natDegree_sub_le _ _) (by change f.natDegree ≤ 7 at h₃; omega)
    rw [← heq,hd] at hv
    change f.natDegree ≤ 6
    omega
  have ha (z ε : K) (e : EndPoint z ε) := (s.local_bounds h.ends e).1
  obtain ⟨u,hu⟩ := constant_factor (dvd_sub (both_dvd (k := 26) ha (by decide))
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide : 3 ≤ 6)) _)) hl'
  have hx : coeffX A 4 = span K^3*(C u+span K^3*L) := by linear_combination hu
  have e₀ : EndPoint (0:K) (-1) := .inl ⟨rfl,rfl⟩
  have e₁ : EndPoint (1:K) 1 := .inr ⟨rfl,rfl⟩
  rw [at_first (k := 26) (j := 2) (ha _ _ e₀) (-1) (i := 4) (by decide),
    at_first (k := 26) (j := 2) (ha _ _ e₁) 1 (i := 4) (by decide),
    e₀.value hx,e₁.value hx]
  norm_num [span]

end Input
end J2.Seven345
