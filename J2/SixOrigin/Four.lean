module

public import J2.SixOrigin.Vanish
public import J2.FourteenB.Origin

/-! # An early fourfold block is linear through degree four after taking the fourth power -/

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

theorem compare_fixed (hi : LogBlock.Level (a^i) d) (ho : LogBlock.Level (ρ^4) d)
    (he : i ≤ n*4) : ρ ∣ a^n := by
  apply power_dvd (by decide : 0 < 4)
  rw [← pow_mul]
  exact ho.dvd.trans (hi.rev.trans (pow_dvd_pow _ he))

variable [CharP (ResidueField O) 5]

theorem cut_char (h : Frame s P V) (hr : red ρ = 0) (ho : LogBlock.Level (ρ^4) W.d) :
    CharP (LogBlock.Cut ρ 1) 5 := by
  apply char5 hr (by decide)
  exact (pow_dvd_pow ρ (by decide : 1 ≤ 4)).trans (ho.dvd.trans
    ((dvd_mul_left W.d _).trans (source h W).dvd))

variable [CharZero K] [IsAlgClosed K]

theorem four_outer (h : Frame s P V) (hd : red W.d = 0)
    (p : SplitAt 1 W.F W.G W.d t 4 5) (hf : ExactFourth (s.f.map red)) : False := by
  obtain ⟨ha,hF,θ,_,_,hθ,_,hl⟩ := fixed h hd p (by decide : 2+4 = 6)
    (by decide : 9+5 = 14) (by decide) (fixed_rigid (.inr (.inl ⟨rfl,rfl⟩)))
  obtain ⟨a,F,G,H,_,he,df,dg,hc,⟨w⟩⟩ := p.piece.center (z:=-t) (i:=4) (j:=5)
    (by rw [p.fp,map_neg,sub_eq_add_neg]) (by rw [p.gq,map_neg,sub_eq_add_neg])
    (by rw [Ne,CharP.cast_eq_zero_iff _ 5];decide) hd (W.source_ne s.ne) (by decide)
  have hw := w.rigid hc (moving_rigid (.inl ⟨df,dg⟩))
  have hm : F.Monic := by
    have hu := p.piece.first
    rwa [he,Monic,leadingCoeff_taylor] at hu
  have h₃ := (hc rfl).2
  rw [df] at h₃
  have ho : LogBlock.Level ((w.ρ^2)^4) W.d := by
    have hh := w.inner_level hw
    rw [df,dg] at hh
    rw [← pow_mul]
    exact hh
  have hr : red (w.ρ^2) = 0 := by rw [map_pow,w.rz,zero_pow (by decide)]
  let φ := proj (w.ρ^2) 1
  let := cut_char h hr ho
  have hz (i : ℕ) (hi : i ≤ 2) : φ (F.coeff i) = 0 := by
    rw [vanish,pow_one,w.first.coeff w.nz,df]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have hv : (reflect 4 p.F).map φ = (1+C (φ a)*X)^4 := by
    rw [he,FourteenB.reflect_four hm df h₃]
    simp only [FourteenB.bent,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one,
      Polynomial.map_pow,map_X,map_C,hz 0 (by decide),hz 1 (by decide),hz 2 (by decide),
      map_zero,zero_mul,add_zero]
  apply drop ho hr (W.source_ne s.ne) (fourth h W hf)
  apply disappear p.first ha hF (by decide) hl (compare_fixed hθ ho (by decide : 2+9 ≤ 3*4))
    (L:=1+C (φ a)*X) (n:=1) _ (by compute_degree!) (by decide)
  rw [hv]
  exact four_power _

end J2.SixOrigin
