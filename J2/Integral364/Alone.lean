module

public import J2.Integral364.Center
public import J2.RatioMoment.Heavy
public import J2.RatioMoment.Table
public import J2.Cover.Full
public import J2.Cover.Representatives

/-! # The sixteenth moment rules out just one pair of triple roots -/

@[expose] public section
noncomputable section
namespace J2.Integral364
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {P Q R H G U V : Plane K}
    {A B T f g F S L D M N W : K[X]} {a b c d k l z u v w t J m n r : K} {i j : ℕ}
open GD

theorem no_zero (h : EndForm 3 4 3 1 A B u J) (hj : J ≠ 0)
    (hd : W.degree < 9) (hw : W.coeff 8 = 0) (ht : A ∣ B-W) : False := by
  have da : A.natDegree = 9 := h.da
  have db : B.natDegree = 12 := h.db
  have ha := ne_zero_of_natDegree_gt (show 0 < A.natDegree by omega)
  have hb := ne_zero_of_natDegree_gt (show 0 < B.natDegree by omega)
  have hn := leadingCoeff_ne_zero.mpr ha
  have hm := leadingCoeff_ne_zero.mpr hb
  obtain ⟨T,hT⟩ := ht
  have hv : W.natDegree ≤ 7 := by
    by_cases hh : W = 0
    · simp [hh]
    have hi : W.natDegree < 9 := (natDegree_lt_iff_degree_lt hh).mpr hd
    have := degree_drop (by omega : W.natDegree ≤ 8) hw (by decide)
    omega
  apply no_remainder (A := unitLeading A) (B := unitLeading B)
    (W := W*C B.leadingCoeff⁻¹) (T := T*C A.leadingCoeff*C B.leadingCoeff⁻¹)
    (J := J*A.leadingCoeff⁻¹*B.leadingCoeff⁻¹) ?_ ((unit_degree ha).trans da)
    ((unit_degree hb).trans db) (unit_monic ha) (unit_monic hb) (by simp [hn,hm,hj]) ?_
  · rw [unitLeading,unitLeading]
    have hc : C A.leadingCoeff*C A.leadingCoeff⁻¹ = 1 :=
      by rw [← map_mul,mul_inv_cancel₀ hn,map_one]
    linear_combination C B.leadingCoeff⁻¹*hT-T*A*C B.leadingCoeff⁻¹*hc
  · have he := h.eqn
    norm_num at he
    rw [unitLeading,unitLeading,derivative_mul,derivative_mul,derivative_C,derivative_C,
      map_mul,map_mul]
    linear_combination C A.leadingCoeff⁻¹*C B.leadingCoeff⁻¹*he
  exact (natDegree_mul_C_le ..).trans hv

variable [IsAlgClosed K]
open MomentOrder RatioMoment

theorem alone (h : Data 3 4 13 11 13 15 P Q R f J)
    (hz : f.rootMultiplicity z = 3) (ho : Orbits f L 2 1)
    (hl : Opposite.masses L = [3,1,1,1]) : False := by
  have hm (t : K) : f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 3 := by
    by_cases he : t = 0
    · rw [he,ho.order_zero]; decide
    rw [ho.order he]
    by_cases hn : L.rootMultiplicity (t^2) = 0
    · simp [hn]
    have hh := (Opposite.masses_mem L).mpr ⟨_,(GD.root_mem ho.ne).mpr
      (Nat.pos_of_ne_zero hn),rfl⟩
    simp [hl] at hh
    omega
  have hc : (group f 3).card ≤ 2 := by
    have ht := ho.sum (fun n => if n = 3 then 1 else 0) (by decide)
    rw [ho.order_zero,← Opposite.masses_sum L (fun n => if n = 3 then 1 else 0),hl,Finset.sum_boole,Nat.cast_id] at ht
    exact ht.le
  have hw := of_table h.table (by decide) (by decide) h.source (by decide)
    (E' := 546) (F' := 728) rfl rfl (by decide) (by decide : 0 < 1) 1
  have hq := quiet_group h.toFace hw hm (i := 16) (N := 128)
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 4 1) rfl hc (by decide) (by decide) (by decide)
    (by decide +kernel) 16 le_rfl
  have hv := hq.at_order hw.monic (z := z) (k := 9) (by
    rw [pow_one,h.first,order_pow h.monic.ne_zero,hz]) (by decide) 0
  rw [pow_zero,one_mul,pow_one,pow_one] at hv
  obtain ⟨U,V,path,h',t⟩ := (h.toFace.chart hz (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 4 1) rfl
  obtain ⟨G,hG,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hG
  have ha := t.endForm h' path h.first h.second (h.toFace.centered z) hG
    (d := 1) rfl (by decide) rfl
  obtain ⟨T,hT,hr,hd⟩ := (hv.shifts (by decide) path).leading (by decide)
    t.ap t.bp t.first t.second rfl (by decide) ha.da
  exact no_zero ha (by simpa using h.jn) hT (hr.trans (zero_mul _)) hd

end J2.Integral364
