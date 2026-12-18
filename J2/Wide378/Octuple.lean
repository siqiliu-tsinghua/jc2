module

public import J2.Wide378.Splits
public import J2.Residue.DoubleMoment

/-! # A nonzero weighted residue at each octuple point -/

@[expose] public section
noncomputable section
namespace J2.Wide378
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R G S T : Plane K} {f : K[X]} {z t a b J v : K}
    {i j k l N : ℕ}

theorem leading (h : Chart (center z P) (center z Q) 2 3 6 4 8) (hz : z ≠ 0)
    (hv : Value (center z P) (center z (quadWeight a*Q)) 16 160 6 0) : False := by
  obtain ⟨U,V,path,_,t⟩ :=
    h.forced (by decide +kernel) (by decide : Nat.Coprime 2 3) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial h (by decide)
  have ha := h.first.column_degree t.ap t.bp t.first
  have hb := h.second.column_degree t.ap t.bp t.second
  obtain ⟨J,hn,hj⟩ := h.equation
  have he := t.end_eqn hj (d := 2) rfl (by decide) rfl
  obtain ⟨B,R,hw,hh,hr⟩ := hv
  have hu := hw.zoom (by decide) hh t.ap t.bp t.first (l := 49) (by decide)
  have hq := t.second
  rw [← Nat.cast_mul] at hq
  let W := zoom 2 3 (center z (quadWeight a))
  let T := Cluster.focus 2 3 24 (center z Q)
  have ht : zoom 2 3 (center z (quadWeight a*Q)) = x K^48*(W*T) := by
    rw [map_mul,map_mul,zoom_eq hq]
    unfold W T Cluster.focus
    rw [← Nat.cast_mul,mul_left_comm]
  rw [ht] at hu
  let A := initialCol (center z P) 2 3 16
  have hp : A ≠ 0 := fun he => by change A.natDegree = 16 at ha; rw [he,natDegree_zero] at ha; omega
  obtain ⟨L,c,_,hd,hc,hdiv⟩ := hu.lead (by decide : 48 < 49) ha hp
    (L := 0) (D := W*T) (by rw [mul_zero,sub_zero])
  have hw' : border W = C (z^2) := by
    simp [W,zoom,quadWeight,center,border_x,sq]
  rw [map_mul,hw'] at hdiv
  have hl : L.natDegree ≤ 12 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n h₁
    by_cases h₂ : 16 ≤ n
    · exact (degree_lt_iff_coeff_zero L 16).mp hd n h₂
    rw [hc]
    interval_cases n
    · rw [entry_zoom_zero _ (by decide : 0 < 3) (by decide),zero_mul]
    · rw [entry_zoom_zero _ (by decide : 0 < 3) (by decide),zero_mul]
    rw [show (48:ℕ) = 3*6+2*15 from rfl,entry_zoom 2 (by decide : 0 < 3),hr,zero_mul]
  apply NinetyNine.Eight.no_short (m := 8) (by decide) (by decide) ha hb
    (J := 3*J/2) (by simp [hn]) (R := C (z^2)⁻¹*L)
  · simp only [Nat.cast_ofNat] at he
    rw [mul_assoc 3,mul_comm (derivative _),← mul_assoc 3] at he
    exact he
  · rw [natDegree_C_mul (inv_ne_zero (pow_ne_zero 2 hz))]
    exact hl
  · have hd' := dvd_mul_of_dvd_right hdiv (C (z^2)⁻¹)
    rw [mul_sub,← mul_assoc,← map_mul,inv_mul_cancel₀ (pow_ne_zero 2 hz),map_one,one_mul] at hd'
    exact hd'

end J2.Wide378
