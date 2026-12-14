module

public import J2.TwoForty.SevenCert
public import J2.TwoHundred.Seven.Read
public import J2.GD.Swapped

/-! # The first moment of a sevenfold terminal angle of type 3 to 4 -/

@[expose] public section
noncomputable section
namespace J2.TwoForty
open Polynomial Check TwoHundred.Seven.Cert IsLocalRing

variable {K : Type*} [Field K] {f g l A B R : Polynomial K} {u L : K}

theorem nonzero [CharP K 29] (h : Good.Segment 4 3 16 f g) (h' : Good.Segment 2 3 6 f l)
    (hf : f.natDegree = 7) (hg : g.natDegree = 9) : l.coeff 5 ≠ 0 := by
  have hx : value (point f) 17 ≠ 0 := by
    rw [value_prime _ (by decide : Nat.Prime 17)]
    change f.coeff 7 ≠ 0
    rw [← hf,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (Good.ne_zero h.f0)
  have gap (i : ℕ) (lo : 10 ≤ i) (hi : i < 16) : Check.eval (point f) (four i) = 0 := by
    rw [eval_jet h (by decide) (by decide) (by decide) (value_label h.f0 hf)
      rfl four_test i hi]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hv := eval_jet h' (by decide) (by decide) (by decide) (value_label h.f0 hf)
    rfl SevenCert.two_test 5 (by decide)
  intro hl
  have hh := (Check.empty _).cons (hv.trans hl)
  have hh := hh.cons (gap 15 (by decide) (by decide))
  have hh := hh.cons (gap 14 (by decide) (by decide))
  have hh := hh.cons (gap 13 (by decide) (by decide))
  have hh := hh.cons (gap 12 (by decide) (by decide))
  have hh := hh.cons (gap 11 (by decide) (by decide))
  have hh := hh.cons (gap 10 (by decide) (by decide))
  exact SevenCert.exclude hx hh

variable [CharZero K] [IsAlgClosed K]

theorem fifth_coeff (h : GD.Terminal 3 4 7 3 16 A B f g u L)
    (hl : GD.Jet 2 3 6 f l) (hd : l.natDegree < 6) : l.coeff 5 ≠ 0 := by
  obtain ⟨k,hk,he⟩ := h.bracket
  have ht := GD.theta_le 4 3 f g
  rw [he,natDegree_C_mul hk,natDegree_X_pow] at ht
  have df : f.natDegree = 7 := by have := h.small.low; have := h.large.low; omega
  have dg : g.natDegree = 9 := by have := h.large.low; omega
  obtain ⟨D,hD⟩ := Good.over_prime K (by decide : Nat.Prime 29)
  let E := AlgebraicClosure (ResidueField D)
  let φ := (algebraMap (ResidueField D) E).comp (residue D)
  obtain ⟨a,F,G,U,_,_,_,hU,dF,dG,_,h₁,h₂⟩ :=
    Good.specialize (p := 29) φ (by decide) (by decide) h.small.base h.large.base hk he
      (by omega) (by decide) (by rw [df,dg]; decide) hl hd (by decide) (by decide)
  have hn := nonzero h₁ h₂ (dF.trans df) (dG.trans dg)
  intro hz
  have hu : U.coeff 5 = 0 := by
    apply D.subtype_injective
    rw [← coeff_map,hU,Good.coeff_dilate,hz,zero_mul,map_zero]
  exact hn (by rw [coeff_map,hu,map_zero])

theorem seven_pole (h : EndForm 3 4 7 3 A B u L) (hn : L ≠ 0)
    (hd : R.degree < 28) (hr : R.coeff 27 = 0) (ht : B ∣ A^2-R) : False := by
  obtain ⟨f,g,hh⟩ := h.compress hn (by decide) (by decide) (by decide) (q := 16) rfl
  obtain ⟨l,hl,hl'⟩ := GD.jet_truncate 2 (by decide : 0 < 3) (by decide : 0 < 6)
    (show f.eval 0 = 1 by rw [← coeff_zero_eq_eval_zero,hh.small.base])
  have hv := hh.swapped_coeff (p := 2) (j := 1) (d := 5) (by decide) (by decide) (by decide)
    (by decide) rfl rfl hd (by simpa using ht) hl
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hh.unit)) (fifth_coeff hh hl hl') (hv.trans hr)

end J2.TwoForty
