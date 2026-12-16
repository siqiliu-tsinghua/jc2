module

public import J2.SevenTen.Dilation
public import J2.SevenTen.Interpret
public import J2.SevenTen.Second
public import J2.SevenTen.Third
public import J2.SevenTen.ZeroChart
public import J2.SevenTen.Eighteen
public import J2.SevenTen.ThirtySeven

/-! # Four nonvanishing conditions at the original characteristic-zero angle -/

@[expose] public section
noncomputable section
namespace J2.SevenTen.Certificate
open Polynomial

variable {K : Type*} [Field K] {f g k : K[X]} {c : K}

theorem normalized [CharP K 73] (h : Root f k)
    (hh : Good.Segment 7 5 17 f g) (hg : g.natDegree ≤ 10) : Formal.Nonzero f k := by
  have h₁ : f.coeff 1 = 5*↑(1:ℕ) := by simp [h.unit]
  refine ⟨fun he => Second.exclude hh h.degree h₁ hg ?_,
    fun he => Third.exclude hh h.degree h₁ hg ?_,
    fun he => Eighteen.exclude hh h.degree h₁ hg ?_,
    fun he => ThirtySeven.exclude hh h.degree h₁ hg ?_⟩
  · exact (h.readK.get (by decide) (by decide)).trans he
  · exact (h.readK2.get (by decide) (by decide)).trans he
  · exact (h.readU.get (by decide) (by decide)).trans he
  · exact h.readL.trans he

theorem field [CharP K 73] (hf : f.natDegree = 7) (hg : g.natDegree ≤ 10)
    (hh : Good.Segment 7 5 17 f g) (hk : Good.Segment 1 5 36 f k) :
    Formal.Nonzero f k := by
  have hx : f.coeff 1 ≠ 0 := fun h =>
    ZeroChart.exclude hh hf (by simp [h]) hg
  have hv : (5:K) ≠ 0 := by
    simpa using Good.natCast_nonzero (K := K) (by decide : 0 < 5) (by decide : 5 < 73)
  let d := 5 / f.coeff 1
  have hd : d ≠ 0 := div_ne_zero hv hx
  exact Formal.Nonzero.scale (d := d)
    (normalized ⟨(Formal.dilate_exact hd _).trans hf,
      by rw [Good.coeff_dilate,pow_one,mul_div_cancel₀ _ hx],
      Formal.dilate_segment hk d⟩ (Formal.dilate_segment hh d)
      (by rw [Formal.dilate_exact hd]; exact hg))

open IsLocalRing in
theorem nonzero [CharZero K] [IsAlgClosed K]
    (hf : f.natDegree = 7) (hg : g.natDegree = 10)
    (hf₀ : f.coeff 0 = 1) (hg₀ : g.coeff 0 = 1)
    (hc : c ≠ 0) (he : GD.theta 7 5 f g = C c*X^17)
    (hk : GD.Jet 1 5 36 f k) (hd : k.natDegree < 36) : Formal.Nonzero f k := by
  obtain ⟨A,hA⟩ := Good.over_prime K (by decide : Nat.Prime 73)
  let E := AlgebraicClosure (ResidueField A)
  let φ := (algebraMap (ResidueField A) E).comp (residue A)
  obtain ⟨d,F,G,H,_,hF,_,hH,dF,dG,_,hu,hv⟩ :=
    Good.specialize (p := 73) φ (by decide) (by decide) hf₀ hg₀ hc he
      (by omega) (by decide) (by omega) hk hd (by decide) (by decide)
  exact Formal.Nonzero.reduce φ hF hH (field (dF.trans hf) (dG.trans hg).le hu hv)

end J2.SevenTen.Certificate
