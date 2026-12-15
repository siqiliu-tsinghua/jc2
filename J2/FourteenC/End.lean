module

public import J2.FourteenC.Eight
public import J2.FourteenC.Separated

/-! # Closing both marks of the third residue family -/

@[expose] public section
noncomputable section
namespace J2.FourteenC
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j n m e : ℕ}
variable {u v x y l τ : O} {r : Gauge O 420}

variable [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 5]

theorem zero (s : Setup O) (hf : s.f.map red = (1+X)^3*bar 0) : False := by
  obtain ⟨r⟩ := gauge (O:=O) (by decide : 0 < 420)
  obtain ⟨P,Q,he,hP,hQ⟩ := s.third_zero hf
  obtain ⟨a,u,c,ht⟩ := triple r s hQ
  obtain ⟨τ,hτ,b,d,hb,hd,hs⟩ := eight r s hP
  have ha : Approx s r 85 a τ b d u c := by
    refine ⟨le_rfl,by decide,ht.center,hb,hd,ht.middle,ht.bottom,?_⟩
    have hh : s.f = reflect 3 Q*reflect 8 P := by
      rw [← reflect_reflect (N:=11) (p:=s.f),← Setup.F,he,show 11 = 8+3 by decide,
        reflect_mul _ _ hP.size.le hQ.size.le,mul_comm]
    rw [hh,ht.form,Polynomial.map_mul,hs,model,← mul_assoc]
    simp only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_one,
      map_X,map_C]
  exact ha.zero hτ (.inr (.inr hf))

theorem exclude (s : Setup O) (ht : t = 0 ∨ t = 3)
    (hf : s.f.map red = (1+X)^3*bar t) : False := by
  rcases ht with rfl|rfl
  · exact zero s hf
  exact three s hf

end J2.FourteenC
