module

public import J2.ThreeEightyFour.AtlasRows
public import J2.TwoForty.Fifteen.Degree

/-! # The four discriminant bounds from the general quadratic midpoint equations -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Single21
open Polynomial TwoForty.Fifteen

variable {K : Type*} [Field K] {a b c d e f g : Polynomial K} {u v z w J : K} {n : ℕ}

theorem System.spectrum (t : System n a b c d e f g u v z w J) :
    Spectrum a b c d e f g J w (-z) u (v/u) := by
  have hn := t.degree
  unfold Degree at hn
  have hu : u*(v/u) = v := mul_div_cancel₀ _ t.coeff.un
  refine ⟨⟨by rw [t.da]; omega,by rw [t.da,t.dd]; omega,t.a0,t.d0,t.jn,t.fourth⟩,
    t.b0,?_,?_,?_,?_⟩
  · rw [map_mul]; linear_combination t.third
  · rw [map_mul,map_neg]; linear_combination t.second
  · rw [hu,map_mul]; linear_combination t.first
  · rw [map_mul]; exact t.last

variable [CharZero K]

theorem System.short (t : System n a b c d e f g u v z w J) :
    (delta a b c).natDegree ≤ if n = 8 then 16 else if n = 4 then 15 else 14 := by
  have hs := t.spectrum
  have ha := t.da
  have hd := t.dd
  have hb := t.db
  have hn := t.degree
  apply degree_limit (r := 8-n) hs.angle (by unfold Degree at hn; omega)
    hs.product hs.variance <;>
    rcases hn with rfl|rfl|rfl|rfl <;> norm_num at * <;> omega

theorem System.middle (t : System n a b c d e f g u v z w J) : b.natDegree = n+8 := by
  have hd := t.short
  have ha := t.da
  have ht := t.dc
  have hn : c ≠ 0 := by intro hz; rw [hz,natDegree_zero] at ht; omega
  have he : 4*a*c = delta a b c+b^2 := (sub_add_cancel _ _).symm
  have hb := t.db
  have hh := natDegree_add_le (delta a b c) (b^2)
  have hm := t.spectrum.angle.na
  rw [← he,natDegree_mul (mul_ne_zero (by norm_num) hm) hn,natDegree_mul
    (show (4:Polynomial K) ≠ 0 by norm_num) hm,natDegree_pow] at hh
  rcases t.degree with rfl|rfl|rfl|rfl <;> norm_num at * <;> omega

theorem System.model (t : System 8 a b c d e f g u v z w J) :
    ∃ (A D : Polynomial K) (j p q r : K), Discriminant.Model 16 24 A D j p q r := by
  have hs := t.spectrum
  have ha : a.natDegree = 16 := t.da
  have hd : d.natDegree = 24 := t.dd
  obtain ⟨j,p,q,r,hr⟩ := hs.angle.necessary (t.middle.trans ha.symm)
    (t.dc.trans ha.symm).le (by rw [ha]; exact t.short) hs.value hs.one hs.two
  exact ⟨_,_,_,_,_,_,hs.angle.model ha hd hr⟩

end J2.ThreeEightyFour.Atlas
