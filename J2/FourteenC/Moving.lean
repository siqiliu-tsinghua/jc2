module

public import J2.FourteenC.Conflict
public import J2.Fourteen.Flip

/-! # The centered triple cannot have both lower coefficients vanish -/

@[expose] public section
noncomputable section
namespace J2.FourteenC
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j n m e : ℕ}
variable {u v x y l τ : O} {r : Gauge O 420}

/-- A centered triple at the first possible scale cannot disappear entirely. -/
structure Triple (r : Gauge O 420) (P : O[X]) (a u c : O) : Prop where
  center : red a = 1
  middle : r.π^70 ∣ u
  bottom : r.π^105 ∣ c
  form : reflect 3 P = (1+C a*X)^3+C u*X^2*(1+C a*X)+C c*X^3
  visible : ¬ (r.π^71 ∣ u ∧ r.π^106 ∣ c)

variable [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 5]

theorem triple (r : Gauge O 420) (s : Setup O) (h : Moving 3 10 (5*s.u) P) :
    ∃ a u c, Triple r P a u c := by
  have h₃ : ((3:ℕ):E) ≠ 0 := by rw [Ne,CharP.cast_eq_zero_iff _ 5];decide
  obtain ⟨a,F,G,H,ha,hP,hf,hg,hc,⟨z⟩⟩ := h.center h₃ s.low s.ne (by decide)
  have hm : F.Monic := by
    have hp := h.monic
    rwa [hP,Monic,leadingCoeff_taylor] at hp
  have hd := z.rigid hc (moving_rigid (.inr ⟨hf,hg⟩))
  have hl := z.level s.unit hd
  rw [hf,hg] at hl
  have hw := r.order hl (by decide) (by decide : 35*height 0 3 10 = 420)
  have h₂ := (hc rfl).2
  rw [hf] at h₂
  refine ⟨a,F.coeff 1,F.coeff 0,ha,z.first.divides z.nz hw.dvd (by rw [hf]),
    z.first.divides z.nz hw.dvd (by rw [hf]),
    by rw [hP,reflect_center hm hf h₂],?_⟩
  rintro ⟨h₁,h₀⟩
  have h₁' := z.first.silent z.nz hw r.low (by rw [hf];decide) h₁
  have h₀' := z.first.silent z.nz hw r.low (by rw [hf];decide) h₀
  have hz : (z.F.map red).eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_map,h₀']
  apply z.block.separate hd hz
  rw [← coeff_zero_eq_eval_zero,coeff_derivative,zero_add,coeff_map,h₁']
  ring

end J2.FourteenC
