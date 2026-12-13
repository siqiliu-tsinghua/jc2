module

public import J2.NinetyNine.EightEntry
public import J2.Poles.Forced
public import J2.Poles.Leading

/-! # Orders one and five in the chart (D,c) = (3,7) -/

@[expose] public section
noncomputable section
namespace J2
open Residue

variable {K : Type*} [Field K] {P Q U V R : Plane K} {v : K} {r s D c k N : ℕ}

theorem Shifts.trivial [CharZero K] (h : Shifts r s c k P Q U V)
    (hc : Chart P Q r s D c k) (hk : D ≤ k) : U = P ∧ V = Q := by
  induction h with
  | refl => exact ⟨rfl,rfl⟩
  | push _ t _ _ _ ih =>
    obtain ⟨rfl,rfl⟩ := ih
    obtain ⟨d,e,u⟩ := hc.cut t
    have hh := u.weight
    have := u.dp
    have := Nat.le_mul_of_pos_left k t.ap
    omega

namespace Poles
variable [CharZero K] [IsAlgClosed K]

theorem five (h : Chart P Q 2 3 3 7 5) : Tie P Q 2 3 5 1 3 := by
  obtain ⟨U,V,path,_,t⟩ := h.forced (by decide +kernel) (by decide : Nat.Coprime 1 3) (by decide)
  obtain ⟨rfl,rfl⟩ := path.trivial h (by decide)
  exact t

theorem one_zero (h : Chart P Q 2 3 3 7 1) (hv : Value P Q 2 N 2 v) (hn : 9 ≤ N) :
    v = 0 := by
  obtain ⟨U,V,path,_,t⟩ := h.forced (by decide +kernel) (by decide : Nat.Coprime 2 1) (by decide)
  obtain ⟨B,R,hw,hb,he⟩ := hv.shifts (by decide) path
  have hh := hw.zoom (by decide) hb (by decide : 0 < 2) (by decide : 0 < 1) t.first
    (by omega : 2*2+5 ≤ 1*N)
  have hq := t.second
  rw [← Nat.cast_mul] at hq
  rw [zoom_eq hq] at hh
  have ht := hh.cancel (by decide : 1*2+2*(2-1) < 5)
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide)) _)
  rw [entry_zoom 2 (by decide : 0 < 1),he] at ht
  exact ht

open Polynomial in
theorem five_nonzero (h : Chart P Q 2 3 3 7 5) (hv : Value P Q 10 N 2 v)
    (hn : 9 ≤ N) : v ≠ 0 := by
  intro hz
  have t := five h
  have hd : (initialCol P 1 3 10).natDegree = 10 :=
    NinetyNine.degree_at_slope (by decide : 0 < 3) h.first (by simpa using t.first)
  have hd' : (initialCol Q 1 3 15).natDegree = 15 :=
    NinetyNine.degree_at_slope (by decide : 0 < 3) h.second (by simpa using t.second)
  obtain ⟨R,hr,he,hdiv⟩ := hv.leading (by decide) t.ap t.bp t.first t.second
    (by decide) (by omega) hd
  rw [hz,zero_mul] at he
  have hr' : R.natDegree ≤ 5+3 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rcases (show n = 9 ∨ 10 ≤ n by omega) with rfl|hl
    · exact he
    · exact (degree_lt_iff_coeff_zero R 10).mp hr n hl
  obtain ⟨J,hj,hJ⟩ := h.equation
  have ht := congrArg border (inward_source t.first t.second hJ)
  rw [border_localJac] at ht
  change _ * initialCol P 1 3 10 * derivative (initialCol Q 1 3 15) -
    derivative (initialCol P 1 3 10) * (_ * initialCol Q 1 3 15) = _ at ht
  norm_num at ht
  apply NinetyNine.Eight.no_short_bound (m := 5) (l := 3) (by decide) (by decide)
    (by decide) hd hd' (mul_ne_zero (by norm_num : ((3:K)/4) ≠ 0) hj) _ hr' hdiv
  apply mul_left_cancel₀ (show (4:Polynomial K) ≠ 0 by norm_num)
  rw [← map_ofNat (C : K →+* Polynomial K) 4,← map_mul,← mul_assoc,
    mul_div_cancel₀ _ (by norm_num : (4:K) ≠ 0),map_mul,map_ofNat]
  linear_combination ht

end Poles
end J2
