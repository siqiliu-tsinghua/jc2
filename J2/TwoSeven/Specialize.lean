module

public import J2.TwoSeven.Irreducible
public import J2.Good.Root

/-! # Specialization of the normalized corner at Z = 609 modulo 1009 -/

@[expose] public section
noncomputable section
namespace J2
open Good IsLocalRing

variable {K : Type*} [Field K] {A : ValuationSubring K}

theorem Good.Red.lit (A : ValuationSubring K) (n : ℕ) [n.AtLeastTwo] :
    Red A (ofNat(n) : K) (ofNat(n) : ResidueField A) := by
  simpa only [Nat.cast_ofNat] using Red.nat A (ofNat(n))

theorem Good.Red.transport {u v : K} {s r : ResidueField A}
    (h : Red A u s) (he : v = u) (hr : r = s) : Red A v r := by rwa [he,hr]

namespace TwoSeven
open Polynomial Check OneSixtyEight.Seven

variable {z : K} {σ : ℕ → K}

theorem prime : Nat.Prime 1009 := by decide +kernel

theorem specialize [CharZero K] (h : quintic z = 0) :
    ∃ A : ValuationSubring K, CharP (ResidueField A) 1009 ∧ Red A z 609 := by
  have hz : aeval (13*z) integralPoly = 0 := by
    simp only [integralPoly,map_add,map_mul,map_pow,map_sub,aeval_X,aeval_C,algebraMap_int_eq,
      Int.coe_castRingHom]
    unfold quintic at h
    push_cast
    linear_combination 2197*h
  have hp : aeval ((↑(13*609:ℕ)):ZMod 1009) integralPoly = 0 := by
    simp only [integralPoly,map_add,map_mul,map_pow,map_sub,aeval_X,aeval_C,algebraMap_int_eq,
      Int.coe_castRingHom]
    decide +kernel
  obtain ⟨A,hA,w⟩ := over_root prime integral_degree.1 integral_irreducible hz hp
  have hn : (13 : ResidueField A) ≠ 0 := by
    rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 1009]; decide
  exact ⟨A,hA,w.solve (Red.lit A 13) hn rfl (by norm_num)⟩

theorem numerator_red (h : Red A z 609) : Red A (numerator z) (numerator 609) := by
  unfold numerator
  repeat' first | exact h | apply Red.sub | apply Red.add | apply Red.mul |
    apply Red.neg | apply Red.pow | apply Red.lit

structure CornerValues (A : ValuationSubring K) (σ : ℕ → K) : Prop where
  one : Red A (value σ 239) 150
  two : Red A (value σ 241) 503
  three : Red A (value σ 251) 352
  four : Red A (value σ 257) 609
  five : Red A (value σ 263) 609
  six : Red A (value σ 269) 949
  seven : Red A (value σ 271) 897

theorem corner_values [CharZero K] (h : Frame σ) (he : value σ 263 = value σ 257) :
    ∃ A : ValuationSubring K, CharP (ResidueField A) 1009 ∧ CornerValues A σ := by
  obtain ⟨E,G,g,hu,hv⟩ := relations h he
  obtain ⟨hp,hk⟩ := g.eliminate h.fourth
  obtain ⟨A,hA,hz⟩ := specialize hp
  have hp' : (1009 : ResidueField A) = 0 := CharP.cast_eq_zero _ 1009
  have h₁ : Red A (value σ 239) 150 := by
    refine (numerator_red hz).solve (Red.lit A 8043264) ?_ hk ?_
    · rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 1009]; decide
    · unfold numerator
      linear_combination 3856356651051*hp'
  have hE : Red A E 806 := by
    refine (((Red.lit A 8).mul h₁).sub hz).solve (Red.lit A 12) ?_ ?_ ?_
    · rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 1009]; decide
    · linear_combination g.fifth
    · linear_combination 9*hp'
  have hG : Red A G 102 := by
    refine ((((Red.lit A 2).mul h₁).sub (Red.one A)).sub ((Red.lit A 4).mul hE)).transport ?_ ?_
    · linear_combination g.fourth
    · linear_combination 3*hp'
  have h₂ : Red A (value σ 241) 503 := by
    have hh := ((hE.sub h₁).pow 2).add ((Red.lit A 2).mul hG)
    refine (((Red.lit A 3).mul hh).sub hz).solve (Red.lit A 3) ?_ ?_ ?_
    · rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 1009]; decide
    · linear_combination g.linear
    · linear_combination -1278*hp'
  have h₃ : Red A (value σ 251) 352 := by
    refine ((h₁.sub ((Red.lit A 2).mul hE)).sub ((Red.lit A 2).mul hG)).transport ?_ ?_
    · linear_combination g.constant
    · linear_combination 2*hp'
  refine ⟨A,hA,h₁,h₂,h₃,hz,he.symm ▸ hz,?_,?_⟩
  · exact (hz.mul (hE.sub h₁)).transport hu (by linear_combination -395*hp')
  · exact (hz.mul ((hG.sub h₂).sub (h₁.mul (hE.sub h₁)))).transport hv
      (by linear_combination 59634*hp')

end TwoSeven
end J2
