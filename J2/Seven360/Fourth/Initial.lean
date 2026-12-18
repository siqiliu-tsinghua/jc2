module

public import J2.Seven360.Fourth.Inside
public import J2.Seven360.Fourth.Inward
public import J2.Seven360.Fourth.Silent

/-! # The first two moments cannot both vanish -/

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


theorem capture (h : Sites 20 U V f J {z,-z} M) (hz : z ≠ -z) (c : Grid U V Z {z,-z})
    (hi : i < 8) (hw : AtIndex U (H*V) 40 100 i a) : measure Z z H i = a := by
  obtain ⟨A,N,F,L,r⟩ := rows c h
  have t : Interior U V f M A N F L J z := ⟨hz,h,Z,c,r⟩
  exact measure_at t c hi hw

theorem first_moment (h : Sites 20 U V f J {z,-z} M) (hz : z ≠ -z)
    (c : Grid U V Z {z,-z}) (hh : measure Z z 1 4 = 0) :
    measure Z z (y K) 4 ≠ 0 := by
  obtain ⟨A,N,F,L,r⟩ := rows c h
  have t : Interior U V f M A N F L J z := ⟨hz,h,Z,c,r⟩
  obtain ⟨⟨_,_,x⟩,_⟩ := t.data
  rw [base_pair hz] at r
  have h₀ := weighted_read r.lead (by decide : 6+1 = 7) (by decide) 0
  have h₁ := weighted_read r.lead (by decide : 6+1 = 7) (by decide) 1
  rw [pow_zero,pow_zero,one_mul,hh,pow_one] at h₀
  rw [pow_one,pow_one,pow_one] at h₁
  intro he
  have hy := coincide (read_one A z) (base_zero z)
  rw [← h₀,← h₁,he,map_zero,mul_zero,zero_add,eval_zero] at hy
  exact x.scale.2.1 hy

omit [CharZero K] [IsAlgClosed K] in
theorem measure_add (W H Z : Plane K) (z e : K) (i : ℕ) :
    measure Z z (W+MvPolynomial.C e*H) i = measure Z z W i+e*measure Z z H i := by
  unfold measure Diagonal.read
  rw [add_mul,mul_assoc,coeffX_add,← vertical_C,coeffX_vertical_mul,add_modByMonic,
    ← smul_eq_C_mul,smul_modByMonic,smul_eq_C_mul,coeff_add,coeff_C_mul]

theorem start (t : InnerMap P Q U V α β) (s : Satellite P Q A)
    (h : Sites 20 U V f J {z,-z} M) (hz : z ≠ -z) (c : Grid U V Z {z,-z}) :
    StartsHere P Q := by
  constructor
  · intro i a hi ha
    have hv : Value P Q 40 400 i a := by
      simpa using s.quiet (G := 1) (i := i) (a := a) (by omega) (by simpa using ha)
    by_contra hn
    have h₀ : 21 ≤ i := by
      have := hv.zoom_min hn (by decide) (by decide : 0 < 1) (by decide : 0 < 1)
        t.left (show x K^60 ∣ _ from ⟨_,t.lower.2⟩) (by decide)
      omega
    have g := t.pull (W := 1) (H := 1) (j := 0) (i := i-21) (a := a)
      (by simp) (by decide) (by rw [one_mul,show 21+0+(i-21) = i by omega];exact hv)
    rw [one_mul] at g
    exact mul_ne_zero (div_ne_zero t.unit' t.unit) hn (h.early
      (k := 13) (by simp [hz]) (by decide) (by omega) g)
  intro h₀ a ha
  have h₁ := t.pull (W := 1) (H := 1) (j := 0) (i := 4) (a := 0) (by simp)
    (by decide) (s.quiet (by decide) (by simpa using h₀))
  have h₂ := t.pull (W := y K) (H := y K) (j := 1) (i := 4) (a := a)
    (by simp [zoom]) (by decide) (s.quiet (by decide) ha)
  rw [mul_zero] at h₁
  exact right_ne_zero_of_mul ((capture h hz c (by decide) h₂).symm.trans_ne
    (first_moment h hz c (capture h hz c (by decide) h₁)))

end Fourth

end J2.Seven360
