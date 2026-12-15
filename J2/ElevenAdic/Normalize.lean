module

public import J2.ElevenAdic.Source

/-! # Fixing the linear coefficient and the amplitude without changing the pure mark -/

@[expose] public section
noncomputable section
namespace J2.ElevenAdic
open Polynomial GD Good ElevenFive IsLocalRing

variable {K : Type*} [Field K] {j k i m n : ℕ} {f g : K[X]} {J a : K}
variable {O : ValuationSubring K}
local notation "E" => ResidueField O
local notation "red" => residue O

structure Normal (O : ValuationSubring K) (j k : ℕ) where
  index : Index j k
  f : Polynomial O
  g : Polynomial O
  p : Polynomial O
  N : Polynomial O
  Z : Polynomial O
  W : Polynomial O
  c : O
  d : O
  J : O
  system : System f p N Z W c d
  dg : g.natDegree ≤ 18
  f₁ : f.coeff 1 = j
  n₀ : N.coeff 0 = 1
  rf : f.map (residue O) = Good.linear 1^j
  rg : g.map (residue O) = Good.linear 1^k
  rn : residue O (N.coeff 25) = 0
  rc : residue O c = 0
  rd : residue O d = 0
  unit : residue O J ≠ 0
  angle : 5*derivative f*g-3*f*derivative g = C (29*J)*X^28

theorem normalize [CharZero K] [CharP (ResidueField O) 29]
    (s : Setup O) (hi : Index j k)
    (hf : s.f.map red = Good.linear 1^j) (ha : red (s.N.coeff 25) = 0) (hd : red s.d = 0) :
    Nonempty (Normal O j k) := by
  obtain ⟨hu,hc,_⟩ := s.survives
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp ((residue_ne_zero_iff_isUnit _).mp hu)
  obtain ⟨a,h₁,h₂⟩ := normalize_left hi hf
  have hg := hi.partner s.pure hf
  have h₃ : O.subtype a ≠ 0 :=
    fun e => one_ne_zero (h₁.symm.trans (by rw [show a = 0 from Subtype.ext e,map_zero]))
  have ht := s.pure.change h₃
  rw [← stretch_map,← stretch_map] at ht
  have hF := (preserve h₁ s.f).trans hf
  have hG := (preserve h₁ s.g).trans hg
  refine ⟨⟨hi,_,_,_,_,_,_,_,_,_,tune s.system a v,(integral_dg ht).le,
    h₂,?_,hF,hG,?_,?_,?_,hi.delta_unit hF hG,integral_angle ht⟩⟩
  · rw [coeff_C_mul,stretch_coeff,pow_zero,mul_one,mul_comm,hv]
  · rw [coeff_C_mul,stretch_coeff,map_mul,map_mul,ha,zero_mul,mul_zero]
  · rw [map_mul,hc,mul_zero]
  · rw [map_mul,hd,mul_zero]

end J2.ElevenAdic
