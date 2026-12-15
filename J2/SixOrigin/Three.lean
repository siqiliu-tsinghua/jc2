module

public import J2.SixOrigin.Four

/-! # The quadratic correction from the triple has zero square -/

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

theorem three_outer (h : Frame s P V) (hd : red W.d = 0)
    (p : SplitAt 1 W.F W.G W.d t 3 10) (hf : ExactFourth (s.f.map red)) : False := by
  obtain ⟨ha,hF,θ,_,_,hθ,_,hl⟩ := fixed h hd p (by decide : 3+3 = 6)
    (by decide : 4+10 = 14) (by decide) (fixed_rigid (.inr (.inr ⟨rfl,rfl⟩)))
  obtain ⟨a,F,G,H,_,he,df,dg,hc,⟨w⟩⟩ := p.piece.center (z:=-t) (i:=3) (j:=10)
    (by rw [p.fp,map_neg,sub_eq_add_neg]) (by rw [p.gq,map_neg,sub_eq_add_neg])
    (by rw [Ne,CharP.cast_eq_zero_iff _ 5];decide) hd (W.source_ne s.ne) (by decide)
  have hw := w.rigid hc (moving_rigid (.inr ⟨df,dg⟩))
  have hm : F.Monic := by
    have hu := p.piece.first
    rwa [he,Monic,leadingCoeff_taylor] at hu
  have h₂ := (hc rfl).2
  rw [df] at h₂
  have ho : LogBlock.Level ((w.ρ^3)^4) W.d := by
    have hh := w.inner_level hw
    rw [df,dg] at hh
    rw [← pow_mul]
    exact hh
  have hr : red (w.ρ^3) = 0 := by rw [map_pow,w.rz,zero_pow (by decide)]
  let φ := proj (w.ρ^3) 1
  let := cut_char h hr ho
  have hz : φ (F.coeff 0) = 0 := by
    rw [vanish,pow_one,w.first.coeff w.nz,df,Nat.sub_zero]
    exact dvd_mul_right ..
  have hr' : φ (F.coeff 1)^2 = 0 := by
    rw [← map_pow,vanish,pow_one,w.first.coeff w.nz,df,mul_pow,← pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide)) _
  have hv : (reflect 3 p.F).map φ =
      (1+C (φ a)*X)^3+C (φ (F.coeff 1))*X^2*(1+C (φ a)*X) := by
    rw [he,reflect_center hm df h₂]
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one,
      Polynomial.map_pow,map_X,map_C,hz,map_zero,zero_mul,add_zero]
  apply drop ho hr (W.source_ne s.ne) (fourth h W hf)
  apply disappear p.first ha hF (by decide) hl (compare_fixed hθ ho (by decide : 3+4 ≤ 2*4))
    (L:=(1+C (φ a)*X)^2+4*C (φ (F.coeff 1))*X^2) (n:=2) _ (by compute_degree!) (by decide)
  rw [hv]
  exact three_power _ hr'

end J2.SixOrigin
