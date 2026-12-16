module

public import J2.PureSevens.Clock
public import J2.Poles.Angle
public import J2.Poles.Face

/-! # The fifth-halves terminal angles cannot account for a vanishing fourth-order pole -/

@[expose] public section
noncomputable section
namespace J2.PureSevens
open Polynomial Residue Poles Check OneSixtyEight.Seven

variable {K : Type*} [Field K] {P Q U V T W H : Plane K} {f g F G L S : K[X]}
    {u v w z a b c d p q x y t e J : K} {i j k m n : ℕ}

variable [CharZero K] [IsAlgClosed K]

theorem angular (h : Face 2 3 18 5 18 P Q f J)
    (hz : f.rootMultiplicity z = 7)
    (hv : Value (center z P) (center z Q) 14 128 20 v) :
    amplitude f 7 z ≠ 0 ∧ ∃ σ, Frame σ ∧ value σ 257 = value σ 263 ∧
      v^17*(amplitude f 7 z)^3*(value σ 101*value σ 197)^4 = J^4*value σ 257^17 := by
  obtain ⟨g,he,hg⟩ := order_factor h.monic.ne_zero z
  rw [hz] at he
  rw [amplitude_factor he]
  obtain ⟨A,B,R,hf,hr,ht,hd⟩ := (h.chart hz (by decide)).contribution h.first h.second
    (h.centered z) (a := 5) (b := 2) (d := 1) (by decide +kernel) (by decide)
    rfl rfl (by decide) rfl (by decide) he hv
  norm_num at hf
  obtain ⟨p,q,hq⟩ := hf.compress (mul_ne_zero (by norm_num : (2:K) ≠ 0) h.jn)
    (by decide) (by decide) (by decide) (q := 17) rfl
  exact ⟨hg,normalize hq h.jn hr ht hd⟩

theorem single (h : Face 2 3 18 5 18 P Q f J)
    (hz : f.rootMultiplicity z = 7) (hv : Value (center z P) (center z Q) 14 128 20 0) :
    False := by
  obtain ⟨_,σ,hs,_,he⟩ := angular h hz hv
  have hn : value σ 257 ≠ 0 := hs.fourth
  simp [h.jn,hn] at he

theorem coupled (h : Face 2 3 18 5 18 P Q f J) (t : Base f a b d)
    (ha : Value (center a P) (center a Q) 14 128 20 v)
    (hb : Value (center b P) (center b Q) 14 128 20 (-v)) : False := by
  obtain ⟨g,hg⟩ := h.clock
  obtain ⟨z,hz,he⟩ := t.ratio hg h.monic h.degree
  obtain ⟨hu,σ,hσ,hs,h₁⟩ := angular h t.first ha
  obtain ⟨hw,τ,hτ,ht,h₂⟩ := angular h t.second hb
  apply no_cancel (b := -amplitude f 7 b) h.jn hu (neg_ne_zero.mpr hw) hz he hσ hs hτ ht h₁
  rw [neg_neg]
  exact h₂

end J2.PureSevens
