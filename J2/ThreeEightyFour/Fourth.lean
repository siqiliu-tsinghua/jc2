module

public import J2.ThreeEightyFour.Five
public import J2.ThreeEightyFour.Table
public import J2.Residue.CarryPowers
public import J2.Residue.RationalWeight
public import J2.Poles.EqualityCap
public import J2.Path.SingleOrbit
public import J2.Cover.Single
public import J2.Cover.Full

/-! # An ordinary and a weighted residue at the fivefold point of (160,384) -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour
open MvPolynomial Poles Residue

variable {K : Type*} [Field K] {P Q H R : Plane K} {f : Polynomial K} {z J : K}

namespace Five

def linear (z a : K) := y K-C z-C a*x K

theorem linear_bound (z a : K) : Bound (dir 1 1) (linear z a) (↑(1:ℕ)) :=
  ((bound_y _ _).sub ((bound_C _ _).mono (by decide))).sub ((bound_x _ _).C_mul _)

theorem linear_test (z a : K) (T : Plane K) :
    ∃ W, test 19 12 z a T (linear z a) = x K^19*W ∧ border W = Polynomial.X := by
  refine ⟨y K+x K^5*T,?_,by simp⟩
  simp only [test,linear,map_mul,map_sub,subst_y,subst_x,subst_C]
  ring

variable [CharZero K] [IsAlgClosed K]
    (h : Data 5 12 8 3 8 5 P Q R f J) (hz : f.rootMultiplicity z = 5)
    (hn : z ≠ 0) (h₀ : 0 < f.rootMultiplicity 0) (hl : ∀ t, t ≠ z → f.rootMultiplicity t ≤ 2)
include h hz hn h₀ hl

theorem plain : entry R 57 39 ≠ 0 := by
  have hw : Value (center z P) (center z Q) 25 300 57 (entry R 57 39) :=
    h.isolate_below hz hn (by decide) h₀ hl (by decide) (by intro j hj h₂; constructor <;> omega)
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hF
  obtain ⟨A,B,T,form,hd,he,hdiv⟩ := (h.chart hz (by decide)).contribution
    h.first h.second (h.centered z) (a := 19) (b := 12) (d := 1)
    (by decide +kernel) (by decide) rfl rfl (by decide) rfl (by decide) hF hw
  obtain ⟨_,_,ht⟩ := form.compress (by norm_num [h.jn]) (by decide) (by decide)
    (by decide) (q := 7) rfl
  intro hx
  exact plain_five ht hd (he.trans (by rw [hx,zero_mul])) hdiv

theorem weighted (hp : Level (dir 1 1) P 40) (hq : Level (dir 1 1) Q 96) (a : K) :
    Value (center z (P^2)) (center z (linear z a*Q)) 50 300 19 0 := by
  have h₂ : Level (dir 1 1) (P^2) (2*40) := by
    unfold Level
    rw [Nat.cast_mul,mul_assoc]
    exact hp.pow 2
  obtain ⟨W,hw,he⟩ := Data.diagonal_test (h.table.monic.pow 2) (by decide) h₂ hq
    (linear_bound z a) (N := 300) (i := 19) (by decide)
  have hb : border (P^2) = f^10 := by rw [map_pow,h.first,← pow_mul]
  rw [← he]
  refine hw.rational_isolate (r := 10) (m := 8) (i := 19) hb h.monic h.degree
    ((Polynomial.rootMultiplicity_pos h.monic.ne_zero).mp h₀) (by decide) hn hz
    (by decide) (by decide) ((h.source.multiple (linear z a)).denominator (by decide : 0 < 2)) ?_
  intro t ht _
  have := hl t ht
  constructor <;> omega

theorem column : False := by
  obtain ⟨U,V,W,g,hp,hq⟩ := h.equality_cap (by decide) (by decide) (z := z)
    (by omega) (by omega) (i := 57) rfl (plain h hz hn h₀ hl)
  obtain ⟨M,N,path,h',t⟩ := (g.chart hz (by decide)).forced (a := 19) (b := 12)
    (by decide +kernel) (by decide) rfl
  obtain ⟨a,T,ht⟩ := path.carry_powers
  have hc : Carry (center z (U^2)) (center z V) (M^2) N a T := by
    rw [map_pow]
    intro G m n i v hm hw
    have hh := @ht 2 1 G m n i v hm (by rw [pow_one]; exact hw)
    rwa [pow_one] at hh
  obtain ⟨F,hF,_⟩ := order_factor g.monic.ne_zero z
  rw [hz] at hF
  have form := t.endForm h' path g.first g.second (g.centered z) hF (d := 1) rfl
    (by decide) rfl
  obtain ⟨_,_,hterm⟩ := form.compress (by norm_num [g.jn]) (by decide) (by decide)
    (by decide) (q := 7) rfl
  obtain ⟨L,hL,hb⟩ := linear_test z a (zoom 19 12 T)
  obtain ⟨D,hd,hr,hdiv⟩ := hc.leading (weighted g hz hn h₀ hl hp hq a)
    (by decide) t.ap t.bp (t.first.inward_power 2) t.second hL rfl (by decide)
    (by rw [t.first.initial_power,Polynomial.natDegree_pow,form.da])
  rw [hb,t.first.initial_power] at hdiv
  exact weighted_five hterm hd (hr.trans (zero_mul _)) hdiv

end Five

theorem track4 [CharZero K] [IsAlgClosed K] (g : Routed P Q H z 5 12 24 8 24 8 4 1 8 3 5 ⟨24,8,[]⟩) : False := by
  have h := g.toBranch
  obtain ⟨hz,hl⟩ := h.single_orbit (l := 2) (by decide) (by decide +kernel)
  obtain ⟨_,_,_,_,g,_,_⟩ := Cover.full h (γ := 5) rfl rfl
  exact Five.column g hz (pow_ne_zero _ h.root_ne) (Cover.positive_zero h).1 hl

end J2.ThreeEightyFour
