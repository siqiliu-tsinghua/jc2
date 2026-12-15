module

public import J2.SixOrigin.Three
public import J2.SixOrigin.Five
public import J2.SixMark.Second

/-! # The zero parameter of the first residue family -/

@[expose] public section
noncomputable section
namespace J2.SixOrigin
open Polynomial IsLocalRing Good LogBlock Fourteen SixMark

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j n m e : ℕ}

variable {u v k x y z l τ : O} {σ : ℕ → ResidueField O} {D : ℕ}
variable {W : Zoom 1 P s.G (5*s.u) U}

variable [CharP (ResidueField O) 5] [CharZero K] [IsAlgClosed K]

theorem zero (s : Setup O) (hf : s.f.map red = sparse 1 0) : False := by
  obtain ⟨P,V,U,h,⟨W⟩⟩ := frame s hf
  by_cases hd : red W.d = 0
  · obtain ⟨t,⟨⟨p⟩⟩|⟨⟨p⟩⟩|⟨⟨p⟩⟩⟩ := cases_at h hd
    · exact five_outer h hd p
    · exact four_outer h hd p (.inl hf)
    exact three_outer h hd p (.inl hf)
  exact SixMark.terminal h hd (.inl hf)

end J2.SixOrigin
