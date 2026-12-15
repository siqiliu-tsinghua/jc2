module

public import J2.ElevenAdic.Exclude2
public import J2.ElevenAdic.Exclude5
public import J2.ElevenAdic.Exclude10

/-! # Only the two exceptional positive factors survive the second variation -/

@[expose] public section
noncomputable section
namespace J2.ElevenAdic
open Polynomial GD Good ElevenFive IsLocalRing

variable {K : Type*} [Field K] {j k i m n : ℕ} {f g : K[X]} {J a : K}
variable {O : ValuationSubring K}
local notation "E" => ResidueField O
local notation "red" => residue O

variable [IsAlgClosed K] [CharZero K] [CharP (ResidueField O) 29]

theorem no_pure (s : Setup O) (hj : j = 2 ∨ j = 5 ∨ j = 10)
    (hf : s.f.map red = Good.linear 1^j) (ha : red (s.N.coeff 25) = 0)
    (hd : red s.d = 0) : False := by
  obtain ⟨k,hi⟩ := Index.exists hj
  obtain ⟨r⟩ := normalize s hi hf ha hd
  obtain ⟨h⟩ := r.zoom
  cases hi with
  | two => exact Mark2.exclude h
  | five => exact Mark5.exclude h
  | ten => exact Mark10.exclude h

theorem extra (s : Setup O) :
    red (s.N.coeff 0) ≠ 0 ∧ red s.c = 0 ∧
    ∃ t : E, (t = 0 ∨ t^2+20*t+25 = 0) ∧ s.f.map red = family 7 3 t ∧
      red (s.N.coeff 25) = (25+24*t+8*t^2+t^3)*red (s.N.coeff 0) ∧
      red s.d = (9+7*t+21*t^2+21*t^3)*red (s.N.coeff 0)^2 := by
  obtain ⟨hu,hc,hs⟩ := s.survives
  refine ⟨hu,hc,?_⟩
  cases hs with
  | pure j hj hf ha hd => exact (no_pure s hj hf ha hd).elim
  | extra t ht hf ha hd => exact ⟨t,ht,hf,ha,hd⟩

end J2.ElevenAdic
