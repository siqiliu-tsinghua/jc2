module

public import J2.Small360.Leading

/-! # The doubled contributions cannot cancel at the origin -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q U V G W R : Plane K}
  {z J u t c w d q : K} {f g L p : K[X]} {v i j a b m n k l : ℕ}
variable [CharZero K] [IsAlgClosed K]

theorem Child.doubles (h : Child P Q f u J v) (hh : ∀ z : K, f.rootMultiplicity z ≤ 2) :
    ∃ q : K, (f.rootMultiplicity 0 = 1 → (∃ S, Clock (4*v) (5*v) f S 1) → q ≠ 0) ∧
      ∀ {G : Plane K} {w t : K}, border G = C w →
        AtIndex P (G*Q) 10 128 (7*v) t → t = w*q := by
  choose! R hR hT using fun z : K => h.double (z := z)
  have hv := h.index
  refine ⟨∑ z ∈ group f 2, R z,?_,?_⟩
  · rintro hz ⟨S,hs⟩ he
    let c := -(3*J/(v:K))/(9*u^2)
    have hv' : (v:K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ht : 9*u^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ h.unit)
    have hc : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr
      (div_ne_zero (mul_ne_zero (by norm_num) h.jn) hv')) ht
    have hp : PowerMoments f 2 3 1 := by
      refine ⟨c,R,hc,?_,?_⟩
      · intro j hj
        rw [show j = 0 by omega]
        simpa using he
      intro z hx
      unfold c
      rw [eq_div_iff ht]
      linear_combination hR z ((mem_group (by decide : 0 < 2)).mp hx)
    obtain ⟨z,hz'⟩ := h.heavy
    exact hp.no_doubles h.monic hs (by omega) (by rw [h.degree]; decide) hz hh
      ⟨z,(mem_group (by decide)).mpr (by have := hh z; omega)⟩
  intro G w t hG ht
  obtain ⟨r,hr,h₀⟩ := h.decompose (by omega) ht
  rw [← hr,Finset.mul_sum]
  symm
  refine (Finset.sum_congr rfl (g := r) ?_).trans
    (Finset.sum_subset (Finset.filter_subset _ _) ?_)
  · intro z hz
    have ho := (mem_group (by decide : 0 < 2)).mp hz
    have ha := h₀ z ((rootMultiplicity_pos h.monic.ne_zero).mp (by omega))
    rw [ho] at ha
    simpa only [hG,eval_C] using (hT z ho ha).symm
  intro z hz hn
  have hp := (GD.root_mem h.monic.ne_zero).mp hz
  have ha := h₀ z ((rootMultiplicity_pos h.monic.ne_zero).mp hp)
  have he : f.rootMultiplicity z ≠ 2 := mt (mem_group (by decide)).mpr hn
  rw [show f.rootMultiplicity z = 1 by have := hh z; omega] at ha
  exact h.light (by omega) ha

end J2.Small360
