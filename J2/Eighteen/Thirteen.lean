module

public import J2.Eighteen.Satellite

/-! # The fivefold contribution and thirteen silent simple roots at slope seventeen thirteenths -/

@[expose] public section
noncomputable section
namespace J2.Eighteen
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V B W : Plane K} {f g L : K[X]} {v w J z a b : K}
    {i j k m n l d c N : ℕ}

theorem quiet (h : Chart P Q 2 3 6 22 1) (hv : Value P Q 2 N 2 v) (hn : 9 ≤ N) :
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

theorem active (h : Chart P Q 2 3 6 22 5) (hv : Value P Q 10 N 2 v)
    (hn : 9 ≤ N) : v ≠ 0 := by
  obtain ⟨U,V,path,g,t⟩ := h.forced (by decide +kernel) (by decide : Nat.Coprime 1 3) (by decide)
  have hv := hv.shifts (by decide) path
  intro hz
  have hd : (initialCol U 1 3 10).natDegree = 10 :=
    NinetyNine.degree_at_slope (by decide : 0 < 3) g.first (by simpa using t.first)
  have hd' : (initialCol V 1 3 15).natDegree = 15 :=
    NinetyNine.degree_at_slope (by decide : 0 < 3) g.second (by simpa using t.second)
  obtain ⟨R,hr,he,hdiv⟩ := hv.leading (by decide) t.ap t.bp t.first t.second
    (by decide) (by omega) hd
  rw [hz,zero_mul] at he
  have hr' : R.natDegree ≤ 5+3 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rcases (show n = 9 ∨ 10 ≤ n by omega) with rfl|hl
    · exact he
    · exact (degree_lt_iff_coeff_zero R 10).mp hr n hl
  obtain ⟨J,hj,hJ⟩ := g.equation
  have ht := congrArg border (inward_source t.first t.second hJ)
  rw [border_localJac] at ht
  change _ * initialCol U 1 3 10 * derivative (initialCol V 1 3 15) -
    derivative (initialCol U 1 3 10) * (_ * initialCol V 1 3 15) = _ at ht
  norm_num at ht
  apply NinetyNine.Eight.no_short_bound (m := 5) (l := 3) (by decide) (by decide)
    (by decide) hd hd' (mul_ne_zero (by norm_num : ((3:K)/13) ≠ 0) hj) _ hr' hdiv
  apply mul_left_cancel₀ (show (13:Polynomial K) ≠ 0 by norm_num)
  rw [← map_ofNat (C : K →+* Polynomial K) 13,← map_mul,← mul_assoc,
    mul_div_cancel₀ _ (by norm_num : (13:K) ≠ 0),map_mul,map_ofNat]
  linear_combination ht

theorem thirteen (h : Chart P Q 2 3 24 3 18) (t : Tie P Q 2 3 18 17 13)
    (u : Cut 2 3 24 3 18 17 13 6 22) (s : Split P Q H 2 3 18 17 13)
    (hz : (col H).rootMultiplicity 0 = 5) (hv : Value P Q 36 300 25 0) : False := by
  exact satellite h t u s rfl (by decide) hz
    (fun h₅ hv => active h₅ hv (by decide))
    (fun h₁ hv => quiet h₁ hv (by decide))
    (hv.next (by decide) t.ap t.bp t.first t.second (by decide) (by decide))

end J2.Eighteen
