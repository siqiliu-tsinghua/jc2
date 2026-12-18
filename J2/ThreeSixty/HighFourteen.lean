module

public import J2.RationalMinors.PowerCrossing
public import J2.RationalMinors.Initial
public import J2.FourteenSix.Split
public import J2.Poles.Isolated
public import J2.Residue.SelectRational

/-! # The initial 2-by-2 determinant at a fourteenfold crossing for Q/P² -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixty
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}
variable {B : Plane K} {L : ℕ → K[X]}

private theorem high (h : Isolated 2 5 6 2 18 14 3 P Q f J)
    (t : Minors.Table (P^2) Q B 72 256 1 L) (hb : border B = border (P^2))
    (hc : RationalMinors.Cap 72 192 3 6 256 1 L) : False := by
  have hv (i j : ℕ) (hi : i ≤ 7) (hj : j ≤ 2) :
      Value (P^2) (y K^j*Q) 56 256 i ((L j).coeff i) := by
    obtain ⟨R,hr,he⟩ := t j hj
    rw [← he,slice_coeff]
    have ho (a : K) : (border B).rootMultiplicity a = 2*(2*f.rootMultiplicity a) := by
      rw [hb,map_pow,h.first,order_pow (pow_ne_zero _ h.monic.ne_zero),order_pow h.monic.ne_zero]
    have hu := hr.select_rational (z := 0) (k := 56) (i := i) (E := 24) (by rw [ho,h.root])
      (by decide) (by decide) (by omega) ((h.toFace.source.multiple (y K^j)).denominator (by decide : 0 < 2))
      (by
        intro a ha _
        rw [ho]
        have := h.light a ha
        constructor
        · omega
        interval_cases i <;> omega)
    simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using hu
  have s := h.toFace.at_zero h.root (by decide)
  have hz (j : ℕ) (hj : j ≤ 2) : X^7 ∣ L j := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    exact (FourteenSix.leading s (hv i j hi.le hj) hi.le hj (by omega)).mpr (by omega)
  have hh := hc.first_two (i := 7) (n := 2) (l := 10) (by decide) (by decide)
    (by decide) (by decide) (by decide) hz
  exact (FourteenSix.leading s (hv 7 1 le_rfl (by decide)) le_rfl (by decide)
    (by decide)).mp hh.2 ⟨rfl,rfl⟩

theorem highFourteen (g : Routed P Q H z 2 5 54 18 48 18 3 1 6 2 14 ⟨48,3,[]⟩) : False := by
  obtain ⟨U,V,J,A,D,h,hj,hu,hv⟩ := RationalMinors.profiles g.toBranch g.centered rfl (by decide)
  obtain ⟨B,L,t,hb,hc⟩ := hu.pair hv hj (p := 2) (by decide) (k := 1) (by decide)
    (e := 6) rfl (N := 256) (by decide) 1 (z^3)
  rw [pow_one] at t
  have hh := isolated g.toBranch (l := 3) (by decide) (by decide +kernel) (h.translate (z^3))
  exact high hh t hb hc

end J2.ThreeSixty
