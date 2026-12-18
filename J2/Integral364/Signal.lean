module

public import J2.Integral364.Place
public import J2.Integral364.Centers

/-! # The sixteenth residue retains the amplitude of each triple center -/

@[expose] public section
noncomputable section
namespace J2.Integral364
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {P Q R H G U V : Plane K}
    {A B T f g F S L D M N W : K[X]} {a b c d k l z u v w t J m n r : K} {i j : ℕ}
open GD

variable [IsAlgClosed K]

theorem from_angle (h : EndForm 3 4 3 1 A B u J) (hj : J ≠ 0)
    (hd : W.degree < 9) (hw : W.coeff 8 = v*A.coeff 9) (ht : A ∣ B-W) :
    angleUnit (u^2*v^5/J) := by
  have da : A.natDegree = 9 := h.da
  have db : B.natDegree = 12 := h.db
  have ha := ne_zero_of_natDegree_gt (show 0 < A.natDegree by omega)
  have hb := ne_zero_of_natDegree_gt (show 0 < B.natDegree by omega)
  have hn := leadingCoeff_ne_zero.mpr ha
  have hm := leadingCoeff_ne_zero.mpr hb
  have ha' : A.leadingCoeff = u^3 := by rw [leadingCoeff,da]; exact h.leadA
  have hb' : B.leadingCoeff = u^4 := by rw [leadingCoeff,db]; exact h.leadB
  have hu : u ≠ 0 := by intro he; exact hn (by rw [ha',he]; simp)
  obtain ⟨T,hT⟩ := ht
  have hv : W.natDegree ≤ 8 := by
    by_cases hh : W = 0
    · simp [hh]
    have hi : W.natDegree < 9 := (natDegree_lt_iff_degree_lt hh).mpr hd
    omega
  have g : Normal (unitLeading A) (unitLeading B) (W*C B.leadingCoeff⁻¹)
      (J*A.leadingCoeff⁻¹*B.leadingCoeff⁻¹) := by
    refine ⟨(unit_degree ha).trans da,(unit_degree hb).trans db,unit_monic ha,unit_monic hb,
      (natDegree_mul_C_le ..).trans hv,?_,?_,by simp [hn,hm,hj]⟩
    · refine ⟨T*C A.leadingCoeff*C B.leadingCoeff⁻¹,?_⟩
      rw [unitLeading,unitLeading]
      have hc : C A.leadingCoeff*C A.leadingCoeff⁻¹ = 1 :=
        by rw [← map_mul,mul_inv_cancel₀ hn,map_one]
      linear_combination C B.leadingCoeff⁻¹*hT-T*A*C B.leadingCoeff⁻¹*hc
    have he := h.eqn
    norm_num at he
    rw [unitLeading,unitLeading,derivative_mul,derivative_mul,derivative_C,derivative_C,
      map_mul,map_mul]
    linear_combination C A.leadingCoeff⁻¹*C B.leadingCoeff⁻¹*he
  intro R hR
  have hx := g.invariant R
  rw [coeff_mul_C,hw,← da,coeff_natDegree,ha',hb'] at hx
  convert hx using 2
  field_simp

theorem signal (h : Face 3 4 13 11 13 P Q f J)
    (hz : f.rootMultiplicity z = 3) (hv : Value (center z P) (center z Q) 9 128 16 v) :
    angleUnit (amplitude f 3 z^2*v^5/J) := by
  obtain ⟨U,V,path,h',t⟩ := (h.chart hz (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 4 1) rfl
  obtain ⟨G,hG,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hG
  have ha := t.endForm h' path h.first h.second (h.centered z) hG (d := 1) rfl (by decide) rfl
  obtain ⟨T,hT,hr,hd⟩ := (hv.shifts (by decide) path).leading (by decide)
    t.ap t.bp t.first t.second rfl (by decide) ha.da
  rw [amplitude_factor hG]
  have he := from_angle ha (by simpa using h.jn) hT hr hd
  simpa using he

end J2.Integral364
