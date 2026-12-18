module

public import J2.GD.Terminal
public import J2.GD.Jet.Quadratic
public import J2.TwoTwentyFour.Second
public import J2.Poles.DataLevel
public import J2.Residue.WeightedKill
public import J2.Residue.RationalSharp
public import J2.Path.Apply

/-! # A tilted linear test for the triple root at degrees 275 and 375 -/

@[expose] public section
noncomputable section
namespace J2.ThreeSeventySeven
open Polynomial Residue Poles
open scoped Classical

namespace Triple

variable {K : Type*} [Field K] [CharZero K]
    {A B f g l R : Polynomial K} {u J : K}

open GD

abbrev Form (A B f g : Polynomial K) (u J : K) :=
  Terminal 11 15 3 11 7 A B f g u J

theorem triple_first (h : Form A B f g u J) : f.coeff 1 ≠ 0 := by
  obtain ⟨a,ha,he⟩ := h.bracket
  have hd := theta_le 15 11 f g
  rw [he,natDegree_C_mul ha,natDegree_X_pow] at hd
  have df : f.natDegree = 3 := by have := h.small.low; have := h.large.low; omega
  have dg : g.natDegree = 4 := by have := h.small.low; have := h.large.low; omega
  have hf : f.coeff 3 ≠ 0 := by
    rw [← df,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr (by intro h; simp [h] at df)
  have hg : g.coeff 4 ≠ 0 := by
    rw [← dg,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr (by intro h; simp [h] at dg)
  have hf' (j : ℕ) (hj : 3 < j) : f.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hg' : g.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  intro h₁
  have h₂ := h.jet.recurrence 2 (by decide)
  have h₃ := h.jet.recurrence 3 (by decide)
  have h₄ := h.jet.recurrence 4 (by decide)
  have h₅ := h.jet.recurrence 5 (by decide)
  have hz := h.jet.first_coeff (by decide)
  have h₀ := h.large.base
  norm_num [h₁] at hz
  norm_num [Finset.sum_range_succ,hg',hf',hz,h₀,h₁] at h₂ h₃ h₄ h₅
  have hv : f.coeff 2*f.coeff 3 = 0 := by
    linear_combination (23*f.coeff 3*h₂ - 2*f.coeff 2*h₃ + 22*h₅) / (-600)
  have hu := (mul_eq_zero.mp hv).resolve_right hf
  rw [hu] at h₄
  apply hg
  linear_combination h₄/44

theorem rational_nonzero (h : Form A B f g u J) (hd : R.degree < 396)
    (hr : R.coeff 395 = 0) (hv : A^12 ∣ X*B^9-R) : False := by
  obtain ⟨l,hl⟩ := jet_exists (f := f) 3 2 (by decide : 0 < 11) h.jet.base
  have he := h.missing (w := 1) (p := 9) (j := 12) (d := 1)
    (by decide) (by decide) (by decide) rfl rfl hd hr (by simpa using hv) hl
  have hh := hl.first_coeff (by decide)
  apply triple_first h
  rw [he] at hh
  norm_num at hh
  exact hh

end Triple

open MvPolynomial Poles Residue

variable {K : Type*} [Field K]
    {P Q H R : Plane K} {f : Polynomial K} {z J : K}

open TwoTwentyFour.Second

theorem linear_test18 (z a : K) (T : Plane K) :
    ∃ W, test 18 11 z a T (linear z a) = x K^18*W ∧ border W = Polynomial.X := by
  refine ⟨y K+x K^4*T,?_,by simp⟩
  simp only [test,linear,map_mul,map_sub,subst_y,subst_x,subst_C]
  ring

variable [CharZero K] [IsAlgClosed K]

theorem weighted (h : Data 11 15 5 4 5 1 P Q R f J) (hz : f.rootMultiplicity z = 3)
    (hn : z ≠ 0) (h₀ : 0 < f.rootMultiplicity 0)
    (hl : ∀ t, t ≠ z → f.rootMultiplicity t ≤ 1) (a : K) :
    Value (center z (P^12)) (center z (linear z a*Q^9)) 396 1700 18 0 := by
  have hp := level_pow h.table.first 12
  have hq := level_pow h.table.second 9
  obtain ⟨W,hw,he⟩ := Data.diagonal_test (h.table.monic.pow 12) (by decide) hp hq
    (linear_bound z a) (N := 1700) (i := 18) (by decide)
  have hb : border (P^12) = f^132 := by rw [map_pow,h.first,← pow_mul]
  rw [← he]
  refine hw.rational_isolate (r := 132) (m := 5) (i := 18) hb h.monic h.degree
    ((Polynomial.rootMultiplicity_pos h.monic.ne_zero).mp h₀) (by decide) hn hz
    (by decide) (by decide) (((h.source.power 9).denominator (by decide : 0 < 12)).multiply
      (linear z a)) ?_
  intro t ht _
  have := hl t ht
  constructor <;> omega

theorem first (b : Routed P Q H z 11 15 20 5 20 5 5 1 5 4 3 ⟨20,5,[]⟩) : False := by
  have h := b.toBranch
  obtain ⟨hz,hl⟩ := h.single_orbit (l := 1) (by decide) (by decide +kernel)
  obtain ⟨_,_,_,_,g,_,_⟩ := Cover.full h (γ := 6) rfl rfl
  obtain ⟨h₀,hh⟩ := Cover.positive_zero h
  obtain ⟨U,V,W,g'⟩ := g.reduce_level (by decide : 0 < 1) (by decide) rfl (by decide)
    h₀ (by omega) (by intro j h₁ h₂; omega)
  obtain ⟨M,N,path,h',t⟩ := (g'.chart hz (by decide)).forced (a := 18) (b := 11)
    (by decide +kernel) (by decide) rfl
  obtain ⟨a,T,ht⟩ := path.carry_powers
  have hc : Carry (center (z^5) (U^12)) (center (z^5) (V^9)) (M^12) (N^9) a T := by
    rw [map_pow,map_pow]
    exact ht 12 9
  obtain ⟨F,hF,_⟩ := order_factor g'.monic.ne_zero (z^5)
  rw [hz] at hF
  have form := t.endForm h' path g'.first g'.second (g'.centered _) hF (d := 1) rfl
    (by decide) rfl
  obtain ⟨_,_,hterm⟩ := form.compress (by norm_num [g'.jn]) (by decide) (by decide)
    (by decide) (q := 7) rfl
  obtain ⟨L,hL,hb⟩ := linear_test18 (z^5) a (zoom 18 11 T)
  obtain ⟨D,hd,hr,hdiv⟩ := hc.leading (weighted g' hz (pow_ne_zero _ h.root_ne) h₀ hl a)
    (by decide) t.ap t.bp (t.first.inward_power 12) (t.second.inward_power 9) hL rfl
    (by decide) (by rw [t.first.initial_power,Polynomial.natDegree_pow,form.da])
  rw [hb,t.first.initial_power,t.second.initial_power] at hdiv
  exact Triple.rational_nonzero hterm hd (hr.trans (zero_mul _)) hdiv

end J2.ThreeSeventySeven
