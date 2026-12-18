module

public import J2.Seven360.Fourth.Interpolation

/-! # Reading all delayed weights through order forty-one -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Fourth

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}

variable {α β u v c e : K}


open FourClusters
omit [CharZero K] [IsAlgClosed K]

def Sampled (P Q : Plane K) (A B D : K[X]) : Prop :=
  ∀ {W : Plane K} {i : ℕ} {v : K}, i < 42 →
    Value (translateY A P) (translateY A (W*Q)) 8 400 i v →
    v = (X^30*(atCurve A W*B+atCurve (A+X^6) W*D)).coeff i

theorem Satellite.sampled (t : Satellite P Q A) (h : MonicY P 48) :
    ∃ B D, Sampled P Q A B D := by
  obtain ⟨F,hF⟩ := t.signal h Q
  obtain ⟨G,hG⟩ := t.signal h (moveY A*Q)
  rw [map_mul,show translateY A (moveY A) = y K by simp [translateY,moveY,subst_along]] at hG
  have h₀ : X^30 ∣ F := by
    refine X_pow_dvd_iff.mpr fun i hi => t.delay
      (W := 1) (by simpa only [one_mul] using hF.atIndex i)
      (n := 0) (by omega) (by decide) (by simp)
  have h₁ : X^36 ∣ G := by
    refine X_pow_dvd_iff.mpr fun i hi => t.delay (hG.atIndex i)
      (n := 6) (by omega) (by decide) (by simp [zoom])
  obtain ⟨B,hB⟩ := h₀
  obtain ⟨D,hD⟩ := h₁
  refine ⟨B-D,D,?_⟩
  intro W i v hi hv
  obtain ⟨g,hg,hd⟩ := two_samples A W
  have hh := (hv.add (hF.read (-atCurve A W) i)).add (hG.read (-g) i)
  rw [map_mul,map_neg,map_neg,neg_mul,neg_mul,← mul_assoc (along g),
    ← sub_eq_add_neg,← sub_eq_add_neg,← sub_mul,← sub_mul] at hh
  have hl := t.delay hh (n := 12) (by omega) le_rfl hd
  rw [hg,show X^30*(atCurve A W*(B-D)+(atCurve A W+X^6*g)*D) =
      atCurve A W*F+g*G by rw [hB,hD];ring,coeff_add]
  rw [neg_mul,neg_mul,coeff_neg,coeff_neg] at hl
  linear_combination hl

end Fourth

end J2.Seven360
