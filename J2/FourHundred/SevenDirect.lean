module

public import J2.Path.Covered
public import J2.Cover.Recover
public import J2.Residue.UnitLeading
public import J2.Residue.Linear
import J2.Poles.Five
import J2.NineBranches.Seven

/-! # The centered first moment extracted from the two even moments -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.SevenPair
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

theorem local_test (h : Face 3 4 5 3 25 P Q f J) (hz : z ≠ 0) (ho : f.rootMultiplicity z = 7)
    (h₀ : Value (center z P) (center z (y K^0*Q)) 21 128 6 0)
    (h₂ : Value (center z P) (center z (y K^2*Q)) 21 128 6 0) : False := by
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero z
  rw [ho] at hF
  have g := h.chart ho (by decide)
  obtain ⟨_,_,path,_,t⟩ := g.forced (a := 2) (b := 3) (by decide +kernel) (by decide) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial g (by decide)
  have ht := t.endForm g Shifts.refl h.first h.second (h.centered z) hF (d := 1) rfl (by decide) rfl
  let L := (y K-MvPolynomial.C z)*Q
  have hv : Vanishes (center z P) (center z ((y K+MvPolynomial.C z)*L)) 21 128 6 := by
    have hs := h₂.add (h₀.pad (-(z^2)) 0)
    rw [pow_zero,one_mul,pow_zero,one_mul,mul_zero,add_zero] at hs
    have he : (y K+MvPolynomial.C z)*L = y K^2*Q+MvPolynomial.C (-(z^2))*Q := by
      unfold L
      rw [map_neg,map_pow]
      ring
    rw [he,map_add,map_mul (center z) (MvPolynomial.C _),center,subst_C]
    exact hs
  have hn : (border (y K+MvPolynomial.C z)).eval z ≠ 0 := by
    simpa [two_mul] using (mul_ne_zero (by norm_num : (2:K) ≠ 0) hz)
  have he : center z L = y K*center z Q := by simp [L,center]
  have hy := MomentLead.y K 2 3
  obtain ⟨hb,hb'⟩ := hy.1.initial_mul t.second
  rw [← he] at hb hb'
  have hv' : Vanishes (center z P) (center z ((y K+MvPolynomial.C z)*L^1)) 21 128 6 := by
    rwa [pow_one]
  obtain ⟨T,hT,hr,hdiv⟩ := hv'.unit_leading hn (by decide) t.ap t.bp
    t.first hb rfl (by decide) ht.da
  rw [pow_one,hb',hy.2,pow_one] at hdiv
  exact NineBranches.seven_pole ht (by norm_num [h.jn]) hT hr hdiv

theorem light_one (h : Face 3 4 5 3 25 P Q f J) (hi : i ≤ 6)
    (hv : Value (center z P) (center z (G*Q)) 3 128 i v) : v = 0 := by
  obtain ⟨B,R,ht,hb,rfl⟩ := hv
  by_contra he
  have hl := ht.power_weight (by decide) hb (by omega) he
    ((h.source.multiple G).centered z) (by decide)
  omega

open scoped Classical in
theorem before (h : Face 3 4 5 3 25 P Q f J)
    (ho : ∀ z, 0 < f.rootMultiplicity z → f.rootMultiplicity z = 1 ∨ f.rootMultiplicity z = 7)
    (hi : i < 6) (hv : AtIndex P (G*Q) 75 128 i v) : v = 0 := by
  obtain ⟨w,hw,ht⟩ := hv.root_sum (r := 3) (m := 25) (c := 1) (by simpa using h.first)
    one_ne_zero h.monic h.degree (by decide) (by decide) (by omega)
  rw [← hw]
  apply Finset.sum_eq_zero
  intro z hz
  have hm := (GD.root_mem h.monic.ne_zero).mp hz
  have hw' := ht z ((rootMultiplicity_pos h.monic.ne_zero).mp hm)
  rcases ho z hm with he|he
  · rw [he] at hw'
    exact light_one h hi.le hw'
  rw [he] at hw'
  exact (h.chart he (by decide)).delay (a := 2) (b := 3) (i := i) (N := 128)
    (by decide +kernel) (by decide) rfl (by omega) (by decide) _ _ hw'

theorem direct (h : Face 3 4 5 3 25 P Q f J)
    (hp : Cover.Character 5 2 (3*5) P) (hq : Cover.Character 5 2 (4*5) Q)
    (hz : z ≠ 0) (ho : ∀ t, t^2 = z^2 → f.rootMultiplicity t = 7)
    (hl : ∀ t, t^2 ≠ z^2 → f.rootMultiplicity t ≤ 1)
    (hv : ∀ j ≤ 2, AtIndex P (y K^j*Q) 75 128 6 0) : False := by
  have hs (j : ℕ) (hj : j ≤ 2) (he : 3*5+6 ≡ j*5+4*5+5 [MOD 2]) :=
    (hv j hj).recover h.first h.monic h.degree (by decide) (by decide) (by decide)
      hp (hq.weight (by decide) j) (by decide) (by decide : 1*5 ≡ 1 [MOD 2])
      he hz (ho z rfl) (by decide) ho (by
        intro t ht hn w hw
        have := hl t hn
        have hu : f.rootMultiplicity t = 1 := by omega
        rw [hu] at hw
        exact light_one h (by decide) hw)
  exact local_test h hz (ho z rfl) (hs 0 (by decide) (by decide)) (hs 2 (by decide) (by decide))

end J2.FourHundred.SevenPair
