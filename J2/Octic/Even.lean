module

public import J2.Octic.Negative
public import J2.TwoTwentyFour.Seventh.Degrees

/-! # Eliminating the five odd spectral constants by degree -/

@[expose] public section
noncomputable section
namespace J2.Octic
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {J : K}
  {h a b c d e m : Polynomial K}

variable {g9 g8 g7 g6 g5 g4 g3 g2 g1 g0 : K}

open TwoTwentyFour.Seventh (drop_term)

variable [CharZero K]

theorem fixed (v : Model Q h a b c d e J) (f : Positive Q h a b c d e g9 g8 g7 g6 g5 g4 g3 g2 g1 g0) :
    (first h a b c d e g9 g7 g6 g5 g4 g3 g1).natDegree = 0 := by
  rw [← derivative_eq_zero]
  apply mul_left_cancel₀ (by norm_num : (8:Polynomial K) ≠ 0)
  rw [← identity1 f,v.source.1.slice_zero (by decide),mul_zero]

set_option maxHeartbeats 2400000 in
theorem vanish (g : Degrees h a b c d e)
    (he : (first h a b c d e g9 g7 g6 g5 g4 g3 g1).natDegree = 0) :
    g9 = 0 ∧ g7 = 0 ∧ g5 = 0 ∧ g3 = 0 := by
  have dh := g.dh
  have da := g.da
  have db := g.db
  have dc := g.dc
  have dd := g.dd
  have de := g.de
  have hn : h ≠ 0 := fun z => by rw [z,natDegree_zero] at dh; contradiction
  unfold first F L M at he
  have h9 : g9 = 0 := by
    by_contra hh
    apply (by decide : (20:ℕ) ≠ 0)
    exact (drop_term hh (j := 20) (by
      rw [natDegree_mul (by norm_num) (pow_ne_zero _ hn),natDegree_ofNat,natDegree_pow,dh])
      (by compute_degree; omega) (by compute_degree; omega)).symm.trans he
  subst g9
  rw [map_zero,zero_mul,zero_add] at he
  have h7 : g7 = 0 := by
    by_contra hh
    apply (by decide : (16:ℕ) ≠ 0)
    exact (drop_term hh (j := 16) (by
      rw [natDegree_mul (by norm_num) (pow_ne_zero _ hn),natDegree_ofNat,natDegree_pow,dh])
      (by compute_degree; omega) (by compute_degree; omega)).symm.trans he
  subst g7
  rw [map_zero,zero_mul,zero_add] at he
  have h5 : g5 = 0 := by
    by_contra hh
    apply (by decide : (12:ℕ) ≠ 0)
    exact (drop_term hh (j := 12) (by
      rw [natDegree_mul (by norm_num) (pow_ne_zero _ hn),natDegree_ofNat,natDegree_pow,dh])
      (by compute_degree; omega) (by compute_degree; omega)).symm.trans he
  subst g5
  rw [map_zero,zero_mul,zero_add] at he
  have h3 : g3 = 0 := by
    by_contra hh
    apply (by decide : (8:ℕ) ≠ 0)
    exact (drop_term hh (j := 8) (by
      rw [natDegree_mul (by norm_num) (pow_ne_zero _ hn),natDegree_ofNat,natDegree_pow,dh])
      (by compute_degree; omega) (by compute_degree; omega)).symm.trans he
  subst g3
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem last_odd (g : Degrees h a b c d e) (v : Model Q h a b c d e J)
    (f : Positive Q h a b c d e 0 g8 0 g6 0 g4 0 g2 g1 g0) : g1 = 0 := by
  have h₁ := fixed v f
  simp only [first,map_zero,zero_mul,zero_add] at h₁
  have h₃ : (third h a b c d e g6 g4 g2 g1).natDegree = 0 := by
    have he := identity3 f
    rw [derivative_eq_zero.mpr h₁,mul_zero,add_zero,v.source.1.slice_zero (by decide)] at he
    exact derivative_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (by norm_num))
  have dh := g.dh
  have da := g.da
  have db := g.db
  have dc := g.dc
  have dd := g.dd
  have de := g.de
  have hm : (third h a b c d e g6 g4 g2 g1 + 2*h*(F a b d e g6 g4+2*C g1*h)).natDegree ≤ 4 :=
    (natDegree_add_le ..).trans (max_le (by omega) (natDegree_mul_le.trans (by
      rw [h₁,add_zero]; compute_degree; omega)))
  rw [show third h a b c d e g6 g4 g2 g1 + 2*h*(F a b d e g6 g4+2*C g1*h) =
    C g1*(6*h^2+2*a) + G a b c d e g6 g4 g2 by unfold third; ring] at hm
  by_contra hh
  have hn : h ≠ 0 := fun z => by rw [z,natDegree_zero] at dh; contradiction
  unfold G M N at hm
  have hr := drop_term hh (t := 6*h^2) (p := 2*a)
    (q := (80*b+8*C g4)*e+(80*c-480*a^2-48*a*C g6+4*C g2)*d)
    (j := 8) (by rw [natDegree_mul (by norm_num) (pow_ne_zero _ hn),
      natDegree_ofNat,natDegree_pow,dh]) (by compute_degree; omega) (by compute_degree; omega)
  omega

theorem even (g : Degrees h a b c d e) (v : Model Q h a b c d e J) :
    ∃ g8 g6 g4 g2 g0, Positive Q h a b c d e 0 g8 0 g6 0 g4 0 g2 0 g0 := by
  obtain ⟨g9,g8,g7,g6,g5,g4,g3,g2,g1,g0,f⟩ := positive v
  obtain ⟨rfl,rfl,rfl,rfl⟩ := vanish g (fixed v f)
  obtain rfl := last_odd g v f
  exact ⟨_,_,_,_,_,f⟩

end J2.Octic
