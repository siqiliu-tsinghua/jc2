module

public import J2.Octic.Laws

/-! # Degrees forced by the first and third constant spectral coefficients -/

@[expose] public section
noncomputable section
namespace J2.Octic
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {J : K}
  {h a b c d e m : Polynomial K}

variable {g9 g8 g7 g6 g5 g4 g3 g2 g1 g0 : K}

variable [CharZero K]

theorem Laws.highG (g : Laws h a b c d e g6 g4 g2) (hf : F a b d e g6 g4 ≠ 0) :
    (G a b c d e g6 g4 g2).natDegree = 4 := by
  have hn : h ≠ 0 := fun h₀ => by have hh := g.dh; rw [h₀,natDegree_zero] at hh; omega
  have hh : (2*h*F a b d e g6 g4).natDegree = 4 := by
    rw [natDegree_mul (mul_ne_zero (by norm_num) hn) hf,natDegree_mul (by norm_num) hn,
      natDegree_ofNat,g.dh,g.one]
  conv_lhs => rw [← sub_add_cancel (G a b c d e g6 g4 g2) (2*h*F a b d e g6 g4)]
  rw [natDegree_add_eq_right_of_natDegree_lt (by rw [g.three,hh]; decide),hh]

theorem Laws.d_ne (g : Laws h a b c d e g6 g4 g2) (hf : F a b d e g6 g4 ≠ 0) : d ≠ 0 := by
  intro h₀
  subst d
  have ht := g.highG hf
  have hl := g.one
  simp only [F,mul_zero,add_zero] at hf hl
  rw [natDegree_mul (left_ne_zero_of_mul hf) (right_ne_zero_of_mul hf)] at hl
  obtain ⟨m,_,hb,_⟩ := g.origin
  simp only [zero_mul,add_zero] at hb
  rw [G,mul_zero,add_zero] at ht
  have hh : (M b g4*e).natDegree ≤ 1 := by unfold M; compute_degree; omega
  omega

theorem Laws.degrees (g : Laws h a b c d e g6 g4 g2) (hf : F a b d e g6 g4 ≠ 0) :
    d.natDegree = 0 ∧ b.natDegree = 2 ∧ (M b g4).natDegree = 2 := by
  obtain ⟨m,hm,hb,_⟩ := g.origin
  have hd := g.d_ne hf
  have hh : m ≠ 0 := fun z => by rw [z,natDegree_zero] at hm; omega
  have hb' : b.natDegree = d.natDegree + 2 := by
    conv_lhs => rw [← add_sub_cancel_right b (d*m)]
    rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [natDegree_mul hd hh,hm]; omega),
      natDegree_mul hd hh,hm]
  have hn : b ≠ 0 := fun z => by rw [z,natDegree_zero] at hb'; omega
  have hM : (M b g4).natDegree = d.natDegree + 2 := by
    have h₁ : (8*C g4).natDegree ≤ 0 := by compute_degree!
    rw [M,natDegree_add_eq_left_of_natDegree_lt (by
      rw [natDegree_mul (by norm_num) hn,natDegree_ofNat]; omega),
      natDegree_mul (by norm_num) hn,natDegree_ofNat,hb']
    omega
  have hm' : M b g4 ≠ 0 := fun z => by rw [z,natDegree_zero] at hM; omega
  have hf' := g.one
  have he := g.e_small
  have ha := g.da
  have ht : (M b g4*d).natDegree ≤ 3 := by
    rw [show M b g4*d = F a b d e g6 g4 - L a g6*e by unfold F; ring,L]
    compute_degree
    omega
  rw [natDegree_mul hm' hd] at ht
  exact ⟨by omega,by omega,by omega⟩

theorem Laws.e_degree (g : Laws h a b c d e g6 g4 g2) (hf : F a b d e g6 g4 ≠ 0) : e.natDegree = 2 := by
  obtain ⟨hd,hb,_⟩ := g.degrees hf
  have hg := g.highG hf
  obtain ⟨m,hm,_,hc⟩ := g.origin
  have ha := g.da
  refine le_antisymm g.e_small ?_
  by_contra! ht
  have hc' : c.natDegree ≤ 3 := by
    conv_lhs => rw [← add_sub_cancel_right c (e*m)]
    exact (natDegree_sub_le ..).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
  have hl : (G a b c d e g6 g4 g2).natDegree ≤ 3 := by
    unfold G M N
    compute_degree
    omega
  omega

theorem Laws.constants (g : Laws h a b c d e g6 g4 g2) (hf : F a b d e g6 g4 ≠ 0) :
    (L a g6).natDegree = 0 ∧ L a g6 ≠ 0 ∧ a.natDegree = 0 := by
  obtain ⟨hd,_,hM⟩ := g.degrees hf
  have he := g.e_degree hf
  have he' : e ≠ 0 := fun z => by rw [z,natDegree_zero] at he; omega
  have hm : M b g4 ≠ 0 := fun z => by rw [z,natDegree_zero] at hM; omega
  have ht : (L a g6*e).natDegree = 2 := by
    rw [show L a g6*e = F a b d e g6 g4 - M b g4*d by unfold F; ring]
    rw [natDegree_sub_eq_right_of_natDegree_lt (by
      rw [g.one,natDegree_mul hm (g.d_ne hf),hM,hd]; decide),
      natDegree_mul hm (g.d_ne hf),hM,hd]
  have hl : L a g6 ≠ 0 := fun z => by rw [z,zero_mul,natDegree_zero] at ht; omega
  rw [natDegree_mul hl he'] at ht
  refine ⟨by omega,hl,?_⟩
  by_cases ha : a = 0
  · simp [ha]
  have hu : (80*a).natDegree ≤ 0 := by
    rw [show 80*a = L a g6-12*C g6 by unfold L; ring]
    compute_degree
    omega
  rw [natDegree_mul (by norm_num) ha,natDegree_ofNat] at hu
  omega

end J2.Octic
