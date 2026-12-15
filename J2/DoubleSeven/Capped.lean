module

public import J2.DoubleSeven.Select
public import J2.Good.Valuation

/-! # Exclusion of the capped branch and forced cancellation of the two residues -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles
open Residue hiding line

open Good IsLocalRing TwoTwentyEight
open Check (value)

variable {K : Type*} [Field K] {A : ValuationSubring K} [CharP (ResidueField A) 5189]
    {p ν R S α x y J m ε c : K} {D : K} {i j : Fin 5} {a b : Bool} {n E : K}

theorem disjoint [CharP K 5189] (hx : x ≠ 0)
    (h₁ : -((tag i a).D:K) = x^13*(tag j b).D)
    (h₂ : x*(tag i a).phi x = (tag j b).phi x⁻¹) : False := by
  apply Check.Horner.exclude (verified i a j b) (x := x)
  · simp only [relation13,Check.Horner.val,Int.cast_natCast,Int.cast_zero,zero_add,
      mul_zero,add_zero]
    linear_combination -h₁
  · simp only [relation5,Check.Horner.val,Int.cast_natCast,Int.cast_neg,mul_zero,add_zero]
    unfold Tag.phi at h₂
    field_simp at h₂
    linear_combination h₂

theorem Sample.opposite [CharZero K] (hm : m ≠ 0) (hn : n ≠ 0)
    (a : Sample (n/m) m (-1) J c y) (b : Sample (m/n) n 1 J c y) : False := by
  obtain ⟨U,hp⟩ := over_prime K ClockSystem.split_prime
  obtain ⟨i,k,D,hd,hD,ha,h₁⟩ := a.reduce hm U
  obtain ⟨j,l,E,he,hE,hb,h₂⟩ := b.reduce hn U
  have h : (n/m)^13*E = -D := by
    rw [div_pow]
    field_simp
    linear_combination -ha-hb
  have hr := hd.neg.divide he hE ((n/m)^13) (by rwa [mul_comm])
  obtain ⟨z,hz,hz'⟩ := hr.root (by decide)
  have hne : z ≠ 0 := by
    intro hu
    apply div_ne_zero (neg_ne_zero.mpr hD) hE
    rw [← hz',hu,zero_pow (by decide : 13 ≠ 0)]
  have ht := h₂ z⁻¹ (by rw [← inv_div]; exact hz.inv hne)
  exact disjoint hne (by rw [hz',div_mul_cancel₀ _ hE])
    ((hz.mul (h₁ z hz)).eq ht (by field_simp))

variable {P Q R' Z : Plane K} {f : K[X]}

theorem Twin.no_cap [CharZero K] [IsAlgClosed K] (h : Twin P Q R' f J)
    (hp : Bound (axis 0) P 8) (hq : Bound (axis 0) Q 12) : False := by
  obtain ⟨M,d⟩ := h.factor
  obtain ⟨Z,t⟩ := h.clear
  obtain ⟨N,U,z,s⟩ := t.centre h hp hq
  obtain ⟨y,a,b⟩ := t.pair s h d
  exact Sample.opposite s.left s.right a b

theorem Twin.cancel [CharZero K] [IsAlgClosed K] (h : Twin P Q R' f J) :
    entry R' 4 39 = 0 := by
  by_contra hn
  have h₀ := h.leftRoot
  obtain ⟨U,V,W,d,hp,hq⟩ := h.bounds_of_residue (z := 0) (by decide) (by decide)
    (by decide) (p := 4) (by decide) rfl (by omega) (by omega) hn
  exact Twin.no_cap ⟨d,h.leftRoot,h.rightRoot,h.simple⟩ hp hq

theorem Clearing.equal [CharZero K] [IsAlgClosed K] (t : Clearing P Q Z)
    (h : Twin P Q R' f J) : entry (center 1 Z) 4 6 = entry (center 0 Z) 4 6 :=
  sub_eq_zero.mp ((t.pole h).symm.trans h.cancel)

end J2.DoubleSeven
