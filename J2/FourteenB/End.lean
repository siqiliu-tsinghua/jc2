module

public import J2.FourteenB.Nested
public import J2.FourteenB.Separated

/-! # Excluding both residues of the fourfold family -/

@[expose] public section
noncomputable section
namespace J2.FourteenB
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j k n m e : ℕ}
variable {u v x y z l τ : O} {r : Gauge O 2200}


variable [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 5]

theorem one (s : Setup O) (hf : s.f.map red = (1+X)^4*bar 1) : False := by
  obtain ⟨r⟩ := gauge (O:=O) (by decide : 0 < 2200)
  obtain ⟨R,S,he,hR,hS⟩ := s.second_one hf
  have h₉ : ((9:ℕ):E) ≠ 0 := by rw [Ne,CharP.cast_eq_zero_iff _ 5];decide
  obtain ⟨a,P,Q,U,ha,hP,hp,hq,hc,⟨z⟩⟩ := hS.center h₉ s.low s.ne (by decide)
  have hm : P.Monic := by
    have hu := hS.monic
    rwa [hP,Monic,leadingCoeff_taylor] at hu
  have h₈ := (hc rfl).2
  rw [hp] at h₈
  have read : Tail z.d z.F → Bounds r P → Orders r P :=
    orders z hp hq hm h₈ ha (.inr (.inl hf)) hR (by rw [he,hP])
  by_cases hd : red z.d = 0
  · obtain ⟨V,A,B,H,W,c,w,hz,hA,hu,h₃,hv,h₀,hV,hv',hW⟩ := split z hp hq h₈ hd s.ne
    have h₈' : z.F.coeff 8 = 0 := by
      rw [z.first.coeff z.nz] at h₈
      exact (mul_eq_zero.mp h₈).resolve_left (pow_ne_zero _ z.nz)
    obtain ⟨ht,hi⟩ := centers hz h₈' hA hu h₃ hV hv' hW
    have hn : Nested z w := ⟨hp,hq,hu,hv,h₃,h₀,hi⟩
    exact hn.impossible (read ht (hn.lower r))
  obtain ⟨ht,hb⟩ := whole r s z hp hq hd
  exact terminal s z hp hq h₈ hd (read ht hb)

theorem exclude (s : Setup O) (ht : t = 1 ∨ t = 3)
    (hf : s.f.map red = (1+X)^4*bar t) : False := by
  rcases ht with rfl|rfl
  · exact one s hf
  exact three s hf

end J2.FourteenB
