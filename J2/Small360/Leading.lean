module

public import J2.Small360.Angle

/-! # The first whole-child coefficient and its multiplicative weight -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q U V G W R : Plane K}
  {z J u t c w d q : K} {f g L p : K[X]} {v i j a b m n k l : ℕ}
variable [CharZero K] [IsAlgClosed K]

namespace Child
variable (h : Child P Q f u J v)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem other (hz : f.rootMultiplicity z = 3) (ht : t ≠ z) :
    f.rootMultiplicity t ≤ 2 := by
  obtain ⟨g,hg,hgn⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hg
  have hn : g ≠ 0 := fun hx => hgn (by simp [hx])
  have hd := h.degree
  have hx := pow_ne_zero 3 (X_sub_C_ne_zero z)
  rw [hg,natDegree_mul hx hn,natDegree_pow,natDegree_X_sub_C] at hd
  rw [hg,rootMultiplicity_mul (mul_ne_zero hx hn),rootMultiplicity_eq_zero
    (by simp [IsRoot,sub_ne_zero.mpr ht]),zero_add]
  have := order_le_degree g t
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem lower (hz : f.rootMultiplicity z = 3) (ht : ∀ t : K, f.rootMultiplicity t ≠ 2)
    (h' : t ≠ z) : f.rootMultiplicity t ≤ 1 := by
  have := h.other hz h'
  have := ht t
  omega

omit [CharZero K] in
theorem decompose (hi : i < 128) (hw : AtIndex P (G*Q) 10 128 i w) :
    ∃ d : K → K, (∑ z ∈ f.roots.toFinset, d z) = w ∧
      ∀ z : K, f.IsRoot z →
        Value (center z P) (center z (G*Q)) (2*f.rootMultiplicity z) 128 i (d z) := by
  have hb : border P = C (u^2)*f^2 := by rw [h.first,mul_pow,map_pow]
  exact hw.root_sum hb (pow_ne_zero _ h.unit) h.monic h.degree (by decide) (by decide) hi

theorem early (hi : i < 6*v ∨ i < 7*v ∧ ∀ z : K, f.rootMultiplicity z ≤ 2)
    (hw : AtIndex P (G*Q) 10 128 i w) : w = 0 := by
  have hv := h.index
  obtain ⟨r,hr,h₀⟩ := h.decompose (by rcases hi with e|⟨e,_⟩ <;> omega) hw
  rw [← hr]
  apply Finset.sum_eq_zero
  intro z hz
  have hp := (GD.root_mem h.monic.ne_zero).mp hz
  have hh := h₀ z ((rootMultiplicity_pos h.monic.ne_zero).mp hp)
  have ht := h.top z
  rcases (show f.rootMultiplicity z = 1 ∨ f.rootMultiplicity z = 2 ∨
      f.rootMultiplicity z = 3 by omega) with he|he|he <;> rw [he] at hh
  · exact h.light (by rcases hi with e|⟨e,_⟩ <;> omega) hh
  · exact h.double_early he (by rcases hi with e|⟨e,_⟩ <;> omega) hh
  exact h.triple_early he (hi.resolve_right fun hx => by have := hx.2 z; omega) hh

theorem signal (hz : f.rootMultiplicity z = 3) :
    ∃ w : K, w ≠ 0 ∧ 196*w^7*(u*amplitude f 3 z)^3 = 3*(2*J/(v:K))^2 ∧
      ∀ {G : Plane K} {t : K}, AtIndex P (G*Q) 10 128 (6*v) t → t = (border G).eval z*w := by
  obtain ⟨w,he,hr⟩ := h.triple hz
  have hv := h.index
  have hv' : (v:K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨w,?_,he,?_⟩
  · intro hw
    have hj := h.jn
    rw [hw,zero_pow (by decide),mul_zero,zero_mul] at he
    exact (mul_ne_zero (by norm_num : (3:K) ≠ 0) (pow_ne_zero 2
      (div_ne_zero (mul_ne_zero (by norm_num : (2:K) ≠ 0) hj) hv'))) he.symm
  intro G t ht
  obtain ⟨r,hs,h₀⟩ := h.decompose (by omega) ht
  have hp := (rootMultiplicity_pos h.monic.ne_zero).mp (show 0 < f.rootMultiplicity z by omega)
  rw [← hs,Finset.sum_eq_single_of_mem z (by simpa using mem_roots h.monic.ne_zero |>.mpr hp)]
  · have hg := h₀ z hp
    rw [hz] at hg
    exact hr hg
  intro t ht hne
  have hl := (GD.root_mem h.monic.ne_zero).mp ht
  have hh := h₀ t ((rootMultiplicity_pos h.monic.ne_zero).mp hl)
  have hl' := h.other hz hne
  rcases (show f.rootMultiplicity t = 1 ∨ f.rootMultiplicity t = 2 by omega) with e|e <;>
    rw [e] at hh
  · exact h.light (by omega) hh
  exact h.double_early e (by omega) hh

end Child

end J2.Small360
