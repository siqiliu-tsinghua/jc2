module

public import J2.FourteenB.Normalize

/-! # The fixed quadratic and reversal at the fourfold center -/

@[expose] public section
noncomputable section
namespace J2.FourteenB
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j k n m e : ℕ}
variable {u v x y z l τ : O} {r : Gauge O 2200}


section
variable {R : Type*} [CommRing R] {f : R[X]}
def bent (a u v c : R) := (1+C a*X)^4+C u*X^2*(1+C a*X)^2+C v*X^3*(1+C a*X)+C c*X^4

theorem reflect_four [Nontrivial R] (hp : f.Monic) (hd : f.natDegree = 4)
    (h₃ : f.coeff 3 = 0) (a : R) :
    reflect 4 (taylor a f) = bent a (f.coeff 2) (f.coeff 1) (f.coeff 0) := by
  conv_lhs => rw [quartic hp hd,h₃,map_zero,zero_mul,add_zero]
  simp only [taylor_apply,add_comp,mul_comp,pow_comp,C_comp,X_comp,
    reflect_add,reflect_linear,reflect_C_mul,reflect_C,bent]
  have hh := reflect_inside a (by decide : 1 ≤ 4)
  rw [pow_one,pow_one,reflect_add,reflect_C] at hh
  rw [hh,reflect_inside a (by decide : 2 ≤ 4)]
  ring

theorem reflect_two [Nontrivial R] (hp : f.Monic) (hd : f.natDegree = 2) :
    reflect 2 f = 1+C (f.coeff 1)*X+C (f.coeff 0)*X^2 := by
  have h₂ := hp.coeff_natDegree
  rw [hd] at h₂
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow,hd]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,reflect_add,reflect_zero,reflect_C_mul_X_pow,
    h₂,map_one,revAt_le (by decide : 0 ≤ 2),revAt_le (by decide : 1 ≤ 2)]
  norm_num
  ring

end

variable [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 5]

theorem origin (r : Gauge O 2200) (s : Setup O) (h : Fixed 2 9 (5*s.u) P) :
    r.π^200 ∣ P.coeff 1 ∧ LogBlock.Level (r.π^400) (P.coeff 0) := by
  obtain ⟨hp,Q,U,hq,⟨w⟩⟩ := h.zoom s.low s.ne (by decide)
  have hd := w.rigid (by intro h₀;contradiction) (fixed_rigid (.inr (.inl ⟨hp,hq⟩)))
  have hl := w.level s.unit hd
  rw [hp,hq] at hl
  have hw := r.order hl (by decide) (by decide : 200*height 1 2 9 = 2200)
  exact ⟨w.first.divides w.nz hw.dvd (by rw [hp]),
    w.first.lead w.nz hw (by rw [hp]) (w.block.off_zero hd)⟩

end J2.FourteenB
