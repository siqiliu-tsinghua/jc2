module

public import J2.TwoSeventyThree.Triple
public import J2.TwoTwentyFour.Second
public import J2.Poles.DataLevel
public import J2.Residue.WeightedKill
public import J2.Residue.RationalSharp
public import J2.Path.Apply

/-! # A tilted linear test for the triple root of (200,275) -/

@[expose] public section
noncomputable section
namespace J2.TwoSeventyThree
open MvPolynomial Poles Residue

variable {K : Type*} [Field K]
    {P Q H R : Plane K} {f : Polynomial K} {z J : K}

open TwoTwentyFour.Second

theorem linear_test13 (z a : K) (T : Plane K) :
    ∃ W, test 13 8 z a T (linear z a) = x K^13*W ∧ border W = Polynomial.X := by
  refine ⟨y K+x K^3*T,?_,by simp⟩
  simp only [test,linear,map_mul,map_sub,subst_y,subst_x,subst_C]
  ring

variable [CharZero K] [IsAlgClosed K]

theorem weighted (h : Data 8 11 5 4 5 1 P Q R f J) (hz : f.rootMultiplicity z = 3)
    (hn : z ≠ 0) (h₀ : 0 < f.rootMultiplicity 0)
    (hl : ∀ t, t ≠ z → f.rootMultiplicity t ≤ 1) (a : K) :
    Value (center z (P^8)) (center z (linear z a*Q^6)) 192 800 13 0 := by
  have hp := level_pow h.table.first 8
  have hq := level_pow h.table.second 6
  obtain ⟨W,hw,he⟩ := Data.diagonal_test (h.table.monic.pow 8) (by decide) hp hq
    (linear_bound z a) (N := 800) (i := 13) (by decide)
  have hb : border (P^8) = f^64 := by rw [map_pow,h.first,← pow_mul]
  rw [← he]
  refine hw.rational_isolate (r := 64) (m := 5) (i := 13) hb h.monic h.degree
    ((Polynomial.rootMultiplicity_pos h.monic.ne_zero).mp h₀) (by decide) hn hz
    (by decide) (by decide) (((h.source.power 6).denominator (by decide : 0 < 8)).multiply
      (linear z a)) ?_
  intro t ht _
  have := hl t ht
  constructor <;> omega

theorem first (b : Routed P Q H z 8 11 20 5 20 5 5 1 5 4 3 ⟨20,5,[]⟩) : False := by
  have h := b.toBranch
  obtain ⟨hz,hl⟩ := h.single_orbit (l := 1) (by decide) (by decide +kernel)
  obtain ⟨_,_,_,_,g,_,_⟩ := Cover.full h (γ := 6) rfl rfl
  obtain ⟨h₀,hh⟩ := Cover.positive_zero h
  obtain ⟨U,V,W,g'⟩ := g.reduce_level (by decide : 0 < 1) (by decide) rfl (by decide)
    h₀ (by omega) (by intro j h₁ h₂; omega)
  obtain ⟨M,N,path,h',t⟩ := (g'.chart hz (by decide)).forced (a := 13) (b := 8)
    (by decide +kernel) (by decide) rfl
  obtain ⟨a,T,ht⟩ := path.carry_powers
  have hc : Carry (center (z^5) (U^8)) (center (z^5) (V^6)) (M^8) (N^6) a T := by
    rw [map_pow,map_pow]
    exact ht 8 6
  obtain ⟨F,hF,_⟩ := order_factor g'.monic.ne_zero (z^5)
  rw [hz] at hF
  have form := t.endForm h' path g'.first g'.second (g'.centered _) hF (d := 1) rfl
    (by decide) rfl
  obtain ⟨_,_,hterm⟩ := form.compress (by norm_num [g'.jn]) (by decide) (by decide)
    (by decide) (q := 7) rfl
  obtain ⟨L,hL,hb⟩ := linear_test13 (z^5) a (zoom 13 8 T)
  obtain ⟨D,hd,hr,hdiv⟩ := hc.leading (weighted g' hz (pow_ne_zero _ h.root_ne) h₀ hl a)
    (by decide) t.ap t.bp (t.first.inward_power 8) (t.second.inward_power 6) hL rfl
    (by decide) (by rw [t.first.initial_power,Polynomial.natDegree_pow,form.da])
  rw [hb,t.first.initial_power,t.second.initial_power] at hdiv
  exact rational_nonzero hterm hd (hr.trans (zero_mul _)) hdiv

end J2.TwoSeventyThree
