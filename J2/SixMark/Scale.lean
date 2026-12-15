module

public import J2.SixMark.Rows
public import J2.Fourteen.Projective
public import J2.Fourteen.Flip

/-! # Reading the four rows at weights four, five, six and zero -/

@[expose] public section
noncomputable section
namespace J2.SixMark
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j n m e : ℕ}

variable {u v k x y z l τ : O} {σ : ℕ → ResidueField O} {D : ℕ}

open Check

/-- The four leading terms, at a possibly noncanonical uniform scale. -/
def Initial (ρ : O) (n : ℕ) (x : O) (t : E) := ∃ u : O, x = ρ^n*u ∧ red u = t

structure Leading (s : Setup O) (ρ : O) (σ : ℕ → ResidueField O) : Prop where
  nz : ρ ≠ 0
  low : red ρ = 0
  depth : ρ^10 ∣ 5
  first : Initial ρ 1 (s.w.coeff 1) (value σ 2)
  second : Initial ρ 2 (s.w.coeff 2) (value σ 3)
  third : ρ^4 ∣ s.w.coeff 3
  fourth : Initial ρ 4 (s.w.coeff 4) (value σ 5)
  r₁ : Initial ρ 6 (response s.w 2) (2*Check.eval σ i₁)
  r₂ : Initial ρ 7 (response s.w 3) (2*Check.eval σ i₂)
  r₃ : Initial ρ 8 (response s.w 4) (2*Check.eval σ i₃)
  r₄ : Initial ρ 9 (response s.w 5) (2*Check.eval σ i₄)

variable [CharP (ResidueField O) 5]

namespace Leading

local notation "ev" => Check.eval σ
theorem positive (h : Leading s ρ σ) (hb : Band s.w (ρ^4*x) (ρ^5*y) (ρ^6*z) l) :
    3*red z-2*value σ 2*red y+value σ 3*red x+ev i₁*red l = 0 := by
  obtain ⟨d,hd⟩ := h.depth
  obtain ⟨u,hu,hU⟩ := h.first
  obtain ⟨v,hv,hV⟩ := h.second
  obtain ⟨a,ha,hA⟩ := h.r₁
  have he : 2394*z-1596*u*y+7*(-81*v+65*u^2)*x+
      (114*a+304*ρ^5*d*u*(s.w^7).coeff 20)*l = 0 := by
    have hh := hb.one
    rw [a₁,b₁,hu,hv,ha,pow_one] at hh
    apply mul_left_cancel₀ (pow_ne_zero 6 h.nz)
    linear_combination hh-304*ρ*u*(s.w^7).coeff 20*l*hd
  have ht := congrArg red he
  simp only [map_zero,map_mul,map_sub,map_add,map_pow,map_ofNat,map_neg,hU,hV,hA,h.low,
    zero_pow (by decide : 5 ≠ 0),mul_zero,zero_mul,add_zero] at ht
  linear_combination 2*ht+(-957*red z+638*value σ 2*red y+227*value σ 3*red x-
    182*value σ 2^2*red x-91*ev i₁*red l)*five E

theorem middle (h : Leading s ρ σ) (hb : Band s.w (ρ^4*x) (ρ^5*y) (ρ^6*z) l) :
    value σ 2*red z-2*value σ 3*red y+ev i₂*red l = 0 := by
  obtain ⟨d,hd⟩ := h.depth
  obtain ⟨u,hu,hU⟩ := h.first
  obtain ⟨v,hv,hV⟩ := h.second
  obtain ⟨c,hc⟩ := h.third
  obtain ⟨a,ha,hA⟩ := h.r₂
  have he : 1596*u*z-3192*v*y+7*(99*ρ*c+65*u*v)*x+
      (228*a+304*ρ^5*d*v*(s.w^7).coeff 20)*l = 0 := by
    have hh := hb.zero
    rw [a₀,b₀,hu,hv,hc,ha,pow_one] at hh
    apply mul_left_cancel₀ (pow_ne_zero 7 h.nz)
    linear_combination hh-304*ρ^2*v*(s.w^7).coeff 20*l*hd
  have ht := congrArg red he
  simp only [map_zero,map_mul,map_sub,map_add,map_pow,map_ofNat,hU,hV,hA,h.low,
    zero_pow (by decide : 5 ≠ 0),mul_zero,zero_mul,zero_add,add_zero] at ht
  linear_combination ht+(-319*value σ 2*red z+638*value σ 3*red y-
    91*value σ 2*value σ 3*red x-91*ev i₂*red l)*five E

theorem minus (h : Leading s ρ σ) (hb : Band s.w (ρ^4*x) (ρ^5*y) (ρ^6*z) l) :
    value σ 5*red x+ev i₃*red l = 0 := by
  obtain ⟨k,hk,hK⟩ := h.fourth
  obtain ⟨a,ha,hA⟩ := h.r₃
  have he : 343*k*x+19*a*l = 0 := by
    have hh := hb.minus
    rw [hk,ha] at hh
    apply mul_left_cancel₀ (pow_ne_zero 8 h.nz)
    linear_combination hh
  have ht := congrArg red he
  simp only [map_zero,map_mul,map_add,map_ofNat,hK,hA] at ht
  linear_combination 2*ht+(-137*value σ 5*red x-15*ev i₃*red l)*five E

theorem last (h : Leading s ρ σ) (hb : Band s.w (ρ^4*x) (ρ^5*y) (ρ^6*z) l) :
    value σ 5*red y-ev i₄*red l = 0 := by
  obtain ⟨d,hd⟩ := h.depth
  obtain ⟨u,hu,hU⟩ := h.first
  obtain ⟨k,hk,hK⟩ := h.fourth
  obtain ⟨a,ha,hA⟩ := h.r₄
  have he : 6384*k*y+7*(261*ρ^5*d*s.w.coeff 5-65*u*k)*x+
      (228*a-304*ρ^5*d*k*(s.w^7).coeff 20)*l = 0 := by
    have hh := hb.last
    rw [a₂,b₂,hu,hk,ha,pow_one] at hh
    apply mul_left_cancel₀ (pow_ne_zero 9 h.nz)
    linear_combination hh-(1827*ρ^4*s.w.coeff 5*x-304*ρ^4*k*(s.w^7).coeff 20*l)*hd
  have ht := congrArg red he
  simp only [map_zero,map_mul,map_sub,map_add,map_pow,map_ofNat,hU,hK,hA,h.low,
    zero_pow (by decide : 5 ≠ 0),mul_zero,zero_mul,zero_sub,sub_zero] at ht
  linear_combination -ht+(1277*value σ 5*red y-91*value σ 2*value σ 5*red x+
    91*ev i₄*red l)*five E

theorem finish [IsAlgClosed K] (h : Leading s ρ σ) (hk : value σ 5 ≠ 0)
    (hr : Zeroes σ rest) : False := by
  obtain ⟨x,y,z,l,hb,_,hl⟩ := s.test.project (pow_ne_zero 4 h.nz) (pow_ne_zero 5 h.nz)
    (pow_ne_zero 6 h.nz) one_ne_zero
  rw [one_mul] at hb
  have hs : x*z = y^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 10 h.nz)
    linear_combination hb.square
  have ht : Rows σ (red x) (red y) (red z) (red l) :=
    ⟨hl,by rw [← map_mul,hs,map_pow],h.positive hb,h.middle hb,h.minus hb,h.last hb⟩
  exact ht.finish hk hr

end Leading

end J2.SixMark
