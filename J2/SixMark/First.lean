module

public import J2.SixMark.Chart

/-! # Matching the actual monic sextic with the remainder calculation -/

@[expose] public section
noncomputable section
namespace J2.SixMark
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j n m e : ℕ}

variable {u v k x y z l τ : O} {σ : ℕ → ResidueField O} {D : ℕ}
variable {W : Zoom 1 P s.G (5*s.u) U}

open Check

theorem compare (hn : ρ ≠ 0) (hr : red ρ = 0) (hi : i < n)
    (he : proj ρ n ρ^i * proj ρ n a = proj ρ n ρ^i * proj ρ n b) :
    red a = red b := by
  rw [← sub_eq_zero,← map_sub]
  exact cut_read hn hr hi (by rw [map_sub,mul_sub,he,sub_self])

variable [CharZero K] [CharP (ResidueField O) 5]
variable (h : Frame s P V)
variable (hc : Chart s W.ρ u v c k (W.F.coeff 1) (W.F.coeff 0) (V.coeff 0))
local notation "γ" => (red ∘ atRoot u v c k (W.F.coeff 1) (W.F.coeff 0) (V.coeff 0))
include h hc

theorem terms :
    red (W.F.coeff 5) = 4*red u ∧
    red (W.F.coeff 4) = 4*red v+6*red u^2 ∧
    red (W.F.coeff 3) = 12*red u*red v+4*red u^3 ∧
    red (W.F.coeff 2) = 4*red k+6*red v^2+12*red u^2*red v+red u^4 := by
  let φ := proj W.ρ 10
  obtain ⟨h₁,h₂,h₃,h₄⟩ := coefficients (h.view φ (vanish.mpr hc.depth))
  rw [scaled h W (by decide)] at h₁
  rw [scaled h W (by decide)] at h₂
  rw [scaled h W (by decide)] at h₃
  rw [scaled h W (by decide)] at h₄
  simp only [coeff_map,hc.first,hc.second,hc.third,hc.fourth,map_pow,map_mul] at h₁ h₂ h₃ h₄
  have e₁ := compare W.nz W.rz (by decide : 1 < 10) (a:=W.F.coeff 5)
    (b:=4*u) (by rw [h₁,map_mul,map_ofNat];ring)
  have e₂ := compare W.nz W.rz (by decide : 2 < 10) (a:=W.F.coeff 4)
    (b:=4*v+6*u^2) (by rw [h₂];simp only [map_mul,map_add,map_pow,map_ofNat];ring)
  have e₃ := compare W.nz W.rz (by decide : 3 < 10) (a:=W.F.coeff 3)
    (b:=4*W.ρ*c+12*u*v+4*u^3) (by rw [h₃];simp only [map_mul,map_add,map_pow,map_ofNat];ring)
  have e₄ := compare W.nz W.rz (by decide : 4 < 10) (a:=W.F.coeff 2)
    (b:=4*k+12*W.ρ*u*c+6*v^2+12*u^2*v+u^4)
    (by rw [h₄];simp only [map_mul,map_add,map_pow,map_ofNat];ring)
  simp only [map_add,map_mul,map_pow,map_ofNat,W.rz,mul_zero,zero_mul,zero_add,add_zero]
    at e₁ e₂ e₃ e₄
  exact ⟨e₁,e₂,e₃,e₄⟩

theorem sextic : ModelsCoeffs γ (.table first) (W.F.map red) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := terms h hc
  have hz : value γ 2 = red u := by rw [value_prime _ (by decide : Nat.Prime 2)];rfl
  have hv : value γ 3 = red v := by rw [value_prime _ (by decide : Nat.Prime 3)];rfl
  have hk : value γ 5 = red k := by rw [value_prime _ (by decide : Nat.Prime 5)];rfl
  have h₂' : value γ 4 = red u^2 := by rw [← hz];exact value_pow γ 2 2
  have hd := W.first.size.trans h.six
  intro i
  rw [coeff_map]
  by_cases hi : i ≤ 6
  · interval_cases i
    · change Check.eval γ [(11,1)] = _
      rw [single,value_prime _ (by decide : Nat.Prime 11)];rfl
    · change Check.eval γ [(7,1)] = _
      rw [single,value_prime _ (by decide : Nat.Prime 7)];rfl
    · change Check.eval γ q₄ = _
      simp only [q₄,Check.eval,show 9=3^2 by decide,show 12=4*3 by decide,
        show 16=2^4 by decide,value_mul,value_pow,hk,h₂',hz,hv,h₄,Int.cast_ofNat,Int.cast_one]
      linear_combination (-red v^2-2*red u^2*red v)*five E
    · change Check.eval γ q₃ = _
      simp only [q₃,Check.eval,show 6=2*3 by decide,show 8=2^3 by decide,
        value_mul,value_pow,hz,hv,h₃,Int.cast_ofNat]
      linear_combination -2*red u*red v*five E
    · change Check.eval γ q₂ = _
      simp only [q₂,Check.eval,h₂',hv,h₂,Int.cast_ofNat,Int.cast_one]
      linear_combination -red u^2*five E
    · change Check.eval γ q₁ = _
      simp only [q₁,Check.eval,hz,h₁,Int.cast_ofNat,add_zero]
    · change Check.eval γ [(1,1)] = _
      rw [single,value_one,← hd,W.first.monic.coeff_natDegree,map_one]
  rw [coeff_eq_zero_of_natDegree_lt (show W.F.natDegree < i by omega),map_zero red,Series.table,List.getElem?_eq_none
    (by change 7 ≤ i;omega)]
  rfl

end J2.SixMark
