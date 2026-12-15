module

public import J2.SixMark.First

/-! # The degree-fourteen partner and the common-width obstruction -/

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

variable [CharP (ResidueField O) 5]

theorem slot (h : Frame s P V) (hd : red W.d ≠ 0) (hi : i ≤ 2)
    (he : s.w.coeff i = W.ρ^i*x) : red (W.G.coeff (14-i*5)) = (red x)^5 := by
  let φ := proj W.ρ 20
  let := char5 W.rz (by decide : 0 < 20) (full h hd).dvd
  have hx := companion (s.stem.map φ) hi
  have hg := W.second.coeff W.nz (14-i*5)
  have hr : s.G.coeff (14-i*5) = s.g.coeff (i*5) := by
    rw [Setup.G,coeff_reflect,revAt_le (by omega),Nat.sub_sub_self (by omega)]
  rw [s.Gdegree,Nat.sub_sub_self (by omega),hr] at hg
  rw [coeff_map,coeff_map,hg,he,map_mul,map_pow,map_mul,map_pow,mul_pow,← pow_mul,
    ← map_pow φ x] at hx
  rw [← map_pow]
  exact compare W.nz W.rz (by omega : i*5 < 20) hx

local notation "γ" => (red ∘ atRoot u v c k (W.F.coeff 1) (W.F.coeff 0) (V.coeff 0))

variable [CharZero K]

theorem partner (h : Frame s P V) (hd : red W.d ≠ 0)
    (hc : Chart s W.ρ u v c k (W.F.coeff 1) (W.F.coeff 0) (V.coeff 0)) :
    ModelsCoeffs γ (.table second) (W.G.map red) := by
  have hg := W.second.size.trans s.Gdegree
  intro i
  by_cases hi : i ≤ 14
  · by_cases hq : ¬5 ∣ i+1
    · rw [W.block.fixed_residue hq]
      have h₀ : Series.table second i = [] := by
        have h₄ : i ≠ 4 := by omega
        have h₉ : i ≠ 9 := by omega
        have h₁ : i ≠ 14 := by omega
        interval_cases i <;> first | rfl | contradiction
      rw [h₀];rfl
    rw [coeff_map]
    rcases (show i = 4 ∨ i = 9 ∨ i = 14 by omega) with rfl|rfl|rfl
    · change Check.eval γ [(3^5,1)] = _
      rw [single,value_pow,value_prime _ (by decide : Nat.Prime 3)]
      exact (slot h hd (by decide : 2 ≤ 2) hc.second).symm
    · change Check.eval γ [(2^5,1)] = _
      rw [single,value_pow,value_prime _ (by decide : Nat.Prime 2)]
      exact (slot h hd (by decide : 1 ≤ 2) (x:=u) (by rw [pow_one,hc.first])).symm
    change Check.eval γ [(1,1)] = _
    rw [single,value_one,← hg,W.second.monic.coeff_natDegree,map_one]
  rw [coeff_eq_zero_of_natDegree_lt (show (W.G.map red).natDegree < i by
    rw [W.second.monic.natDegree_map];omega),Series.table,List.getElem?_eq_none
    (by change 15 ≤ i;omega)]
  rfl

theorem terminal [IsAlgClosed K] (h : Frame s P V) (hd : red W.d ≠ 0)
    (hf : ExactFourth (s.f.map red)) : False := by
  obtain ⟨u,v,c,k,hk,hc⟩ := chart h hd hf
  obtain ⟨l,hl⟩ := W.remainder
  rw [pow_one] at hl
  apply hc.leading.finish
  · rw [value_prime _ (by decide : Nat.Prime 5)]
    exact hk
  exact remainder (sextic h hc) (partner h hd hc)
    (by rw [W.first.monic.natDegree_map,W.first.size,h.six])
    (by rw [W.second.monic.natDegree_map,W.second.size,s.Gdegree]) hl

end J2.SixMark
