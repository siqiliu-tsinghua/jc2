module

public import J2.ThreeEightyNine.Jet.Normalize
public import J2.ClockReduction.Good

/-! # Integrality of relative weights and slope errors at a good fibre -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Jet
open Polynomial Eightfold.Mother IsLocalRing

variable {K : Type*} [Field K] {O : ValuationSubring K}
  {a b c x y z : O} {L : O[X]} {u v w : K}

theorem integral_power {A B : O} {n : ℕ} (hn : n ≠ 0) (ha : residue O A ≠ 0)
    (he : O.subtype A*u^n = O.subtype B) : ∃ U : O, O.subtype U = u := by
  by_cases h : u ∈ O
  · exact ⟨⟨u,h⟩,rfl⟩
  have hu : u ≠ 0 := fun h0 => h (h0 ▸ O.zero_mem)
  let V : O := ⟨u⁻¹,(O.mem_or_inv_mem _).resolve_left h⟩
  have hv : residue O V = 0 := by
    rw [residue_eq_zero_iff,← O.coe_mem_nonunits_iff]
    exact (O.inv_mem_nonunits_iff.mpr (Or.inr h))
  have hd : A = B*V^n := by
    apply Subtype.ext
    change O.subtype A = O.subtype (B*V^n)
    rw [map_mul,map_pow,← he,mul_assoc,← mul_pow,
      show u*O.subtype V = 1 from mul_inv_cancel₀ hu,one_pow,mul_one]
  exact (ha (by rw [hd,map_mul,map_pow,hv,zero_pow hn,mul_zero])).elim

theorem cubVal_map {R S : Type*} [CommRing R] [CommRing S] (i : R →+* S)
    (a b c x : R) (L : R[X]) :
    i (cubVal a b c x L) = cubVal (i a) (i b) (i c) (i x) (L.map i) := by
  simp only [cubVal,map_mul,map_pow,map_sub,eval_map_apply]

theorem weight_integral (ha : residue O (cubVal a b c 1 L) ≠ 0) {B : O}
    (he : cubVal (O.subtype a) (O.subtype b) (O.subtype c) u (L.map O.subtype) =
        O.subtype B) : ∃ U : O, O.subtype U = u := by
  apply integral_power (n:=3) (B:=B) (by decide) ha
  rw [cubVal_map,map_one,← he]
  unfold cubVal
  ring

theorem slope_integral [CharP (ResidueField O) 1789] (ha : residue O (L.eval a) ≠ 0)
    (he : eqSlope (O.subtype a) (O.subtype b) (O.subtype c) (O.subtype x)
      (O.subtype y) (O.subtype z) u (L.map O.subtype) = 0) :
    ∃ U : O, O.subtype U = u := by
  have h5 : (5:ResidueField O) ≠ 0 := by
    simpa using (small_ne (K:=ResidueField O) (n:=5) (by decide) (by decide))
  have hi : residue O (5*L.eval a) ≠ 0 := by rw [map_mul,map_ofNat]; exact mul_ne_zero h5 ha
  apply integral_power (n:=1) (B:= -eqSlope a b c x y z 0 L) (by decide) hi
  simp only [pow_one,eqSlope,tang,map_neg,map_mul,map_add,map_sub,map_zero,map_ofNat,
    derivative_map,eval_map_apply] at he ⊢
  linear_combination he

theorem nonzero_cube (ha : residue O a ≠ residue O b) (hb : residue O a ≠ residue O c)
    (hl : residue O (L.eval a) ≠ 0) : residue O (cubVal a b c 1 L) ≠ 0 := by
  simp only [cubVal,map_mul,map_pow,map_sub,mul_one]
  exact mul_ne_zero hl (pow_ne_zero 3 (mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)))

theorem weight_nonzero (h : residue O (cubVal a b c x L) ≠ 0) : residue O x ≠ 0 := by
  intro hz
  exact h (by simp [cubVal,hz])

end J2.ThreeEightyNine.Jet
