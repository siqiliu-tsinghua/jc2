module

public import J2.Ninefold.Reduction
public import J2.GD.Jet.Amplitude

/-! # The third Hankel determinant of the square root survives at eleven -/

@[expose] public section
noncomputable section
namespace J2.Twin107
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R H : Plane K} {z b v J u : K}
    {f g A B F W : K[X]} {i j m k l : ℕ} {p : Fin 2 → K}

open GD Ninefold IsLocalRing

def delta {S : Type*} [CommRing S] (w : ℕ → S) :=
  w 6 * (w 5 * w 7 - w 6 ^ 2)

theorem reduce [CharP K 11] (hr : Root W f g) (hf : f = eight 1 ∨ f = five 1) :
    delta W.coeff ≠ 0 := by
  unfold delta
  rcases hf with he|he
  · rw [hr.eight he (by decide),hr.eight he (by decide),hr.eight he (by decide),
      ← Int.cast_pow,← Int.cast_mul,← Int.cast_sub,← Int.cast_mul,Ne,CharP.intCast_eq_zero_iff _ 11]
    decide
  rw [hr.five he (by decide),hr.five he (by decide),hr.five he (by decide),
    ← Int.cast_pow,← Int.cast_mul,← Int.cast_sub,← Int.cast_mul,Ne,CharP.intCast_eq_zero_iff _ 11]
  decide

variable [CharZero K] [IsAlgClosed K]

theorem determinant (h : Corner f g J) :
    ∃ L : K[X], Agree 22 g (f*L) ∧ delta L.coeff ≠ 0 := by
  obtain ⟨O,hO⟩ := Good.over_prime K (by decide : Nat.Prime 11)
  obtain ⟨t,F,G,_,hf,hg,hm,_,hs⟩ := h.normalized O
  obtain ⟨L,hL⟩ := Good.quotient_jet (by rw [coeff_zero_eq_eval_zero,h.left]) 22 g
  refine ⟨L,by rw [mul_comm]; exact hL.symm,?_⟩
  obtain ⟨V,hV⟩ := hm.root
  have hn := reduce (hV.map (residue O)) hs
  have he := hV.quotient.map O.subtype
  rw [Polynomial.map_mul,hg,hf] at he
  have ht : Agree 22 (Good.dilate t (L*f)) (Good.dilate t g) := Good.agree_stretch hL t
  rw [map_mul] at ht
  have hh := he.trans ht.symm
  have hz : (Good.dilate t f).eval 0 ≠ 0 := by
    rw [← hf,← coeff_zero_eq_eval_zero,coeff_map,hm.left,map_one]
    exact one_ne_zero
  rw [Agree,← sub_mul,mul_comm _ (Good.dilate t f),xpow_cancel hz] at hh
  have hc (i : ℕ) (hi : i < 22) :
      O.subtype (V.coeff i) = L.coeff i*t^i := by
    simpa only [coeff_map,Good.coeff_dilate] using Agree.coeff hh hi
  intro heq
  have h₀ : delta V.coeff = 0 := by
    apply O.subtype_injective
    simp only [delta,map_mul,map_sub,map_pow,map_zero,hc 5 (by decide),hc 6 (by decide),
      hc 7 (by decide)]
    unfold delta at heq
    linear_combination t^18*heq
  apply hn
  simpa only [delta,map_mul,map_sub,map_pow,map_zero,coeff_map] using congrArg (residue O) h₀

end J2.Twin107
