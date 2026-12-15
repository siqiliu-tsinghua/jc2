module

public import J2.FourteenB.Residue

/-! # Orders of the three low centered coefficients in the merged case -/

@[expose] public section
noncomputable section
namespace J2.FourteenB
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j k n m e : ℕ}
variable {u v x y z l τ : O} {r : Gauge O 2200}
variable {D : ℕ} {B T : ResidueField O}
variable {X Y Z H : O}

variable [CharP (ResidueField O) 5] {W : O[X]}

theorem Scaled.link (h : Scaled r W X Y Z H) (hx : red X ≠ 0) (hh : red H ≠ 0) :
    LogBlock.Level (r.π^400*W.coeff 4) (response W 4) := by
  have h₁ : IsUnit (343:O) := by simpa using number_unit O (n:=343) (by decide)
  have h₂ : IsUnit (19:O) := by simpa using number_unit O (n:=19) (by decide)
  have he : r.π^400*W.coeff 4*(343*X) = response W 4*(-19*H) := by
    linear_combination h.band.minus
  exact (LogBlock.Level.of_unit (u:=343*X) (by
    rw [map_mul]
    exact mul_ne_zero ((residue_ne_zero_iff_isUnit _).mpr h₁) hx) rfl).trans
      (LogBlock.Level.of_unit (u:=-19*H) (by
        rw [map_mul,map_neg]
        exact mul_ne_zero (neg_ne_zero.mpr ((residue_ne_zero_iff_isUnit _).mpr h₂)) hh) he).symm

theorem Scaled.fifth (h : Scaled r W X Y Z H) (hh : red H ≠ 0) (h₄ : r.π^440 ∣ W.coeff 4) :
    r.π^1040 ∣ response W 5 :=
  ((residue_ne_zero_iff_isUnit H).mp hh).dvd_mul_right.mp (h.last h₄)

theorem merged_levels (h : Diagram s r D τ b l u v c) (ht : red τ = 1)
    (hf : ExactFourth (s.f.map red)) (he : Scaled r s.w X Y Z H)
    (hx : red X ≠ 0) (hh : red H ≠ 0) :
    LogBlock.Level (r.π^440) u ∧ LogBlock.Level (r.π^840) v ∧ LogBlock.Level (r.π^840) c := by
  let := r.char (by decide : 0 < 841) (by decide)
  obtain ⟨q⟩ := h.shared (by decide : 0 < 841) le_rfl
  have h₄ := s.fourth_level r (by decide : 440*5 = 2200) hf
  have hl : LogBlock.Level (r.π^840) (response s.w 4) := by
    rw [show 840 = 400+440 by decide,pow_add]
    exact ((LogBlock.Level.refl _).mul h₄).trans (he.link hx hh)
  have hb := r.residue h.small (by decide)
  have hv : LogBlock.Level (r.π^840) v := by
    have hu : red (τ^3*(4+2*b)) ≠ 0 := by
      rw [map_mul,map_pow,ht,one_pow,one_mul,map_add,map_mul,hb,mul_zero,add_zero]
      exact (residue_ne_zero_iff_isUnit _).mpr
        (by simpa using number_unit O (n:=4) (by decide))
    have hd : LogBlock.Level (r.π^840) (v*(τ^3*(4+2*b))) := by
      apply hl.congr (by decide : 840 < 841)
      rw [← response_map,q.merged4,mul_comm v]
      simp only [map_add,map_mul,map_pow,map_ofNat]
    exact hd.trans (LogBlock.Level.of_unit hu rfl).symm
  have h₅ := he.fifth hh h₄.dvd
  have ht' : IsUnit τ := (residue_ne_zero_iff_isUnit _).mp (ht.trans_ne one_ne_zero)
  let φ := proj r.π 841
  have hc : φ (c*2) = φ (v*(-(1+3*b))) := by
    have e := q.merged5
    rw [response_map,vanish.mpr ((pow_dvd_pow _ (by decide : 841 ≤ 1040)).trans h₅)] at e
    have hh' := ((ht'.map φ).pow 3).mul_right_eq_zero.mp e.symm
    simp only [map_mul,map_neg,map_add,map_one,map_ofNat]
    linear_combination hh'
  have hu : red (-(1+3*b)) ≠ 0 := by
    rw [map_neg,map_add,map_one,map_mul,hb,mul_zero,add_zero,neg_ne_zero]
    exact one_ne_zero
  have h₂ : red (2:O) ≠ 0 := (residue_ne_zero_iff_isUnit _).mpr
    (by simpa using number_unit O (n:=2) (by decide))
  exact ⟨h.center_level hf,hv,((hv.trans (LogBlock.Level.of_unit hu rfl)).congr
    (by decide : 840 < 841) hc).trans (LogBlock.Level.of_unit h₂ rfl).symm⟩

theorem Diagram.merged [IsAlgClosed K] (h : Diagram s r D τ b l u v c)
    (ht : red τ = 1) (hf : ExactFourth (s.f.map red)) :
    LogBlock.Level (r.π^440) u ∧ LogBlock.Level (r.π^840) v ∧ LogBlock.Level (r.π^840) c := by
  obtain ⟨B,hB,hb⟩ := h.refined.2.2.digit
  obtain ⟨X,Y,Z,H,he⟩ := scaled r s.test
  obtain ⟨hx,hh,_⟩ := h.survive hB hb he
  exact merged_levels h ht hf he hx hh

end J2.FourteenB
