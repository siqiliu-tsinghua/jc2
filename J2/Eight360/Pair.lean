module

public import J2.Eight360.Carry
public import J2.Eight360.Box

/-! # Cancellation on the inner pair would be necessary -/

@[expose] public section
noncomputable section
namespace J2.Eight360
open Polynomial Poles Residue
open scoped Classical

open Octuple Minors
variable {K : Type*} [Field K] {P Q H U V T : Plane K} {f g : K[X]} {J z w u a b : K}
    {h i j k l m n d : ℕ} {M L : ℕ → K[X]}
variable {α β c v : K} {B R : Plane K}

structure Doublet (f : K[X]) (z w : K) : Prop where
  zero : f.rootMultiplicity 0 = 1
  ne : z ≠ w
  first : f.rootMultiplicity z = 8
  second : f.rootMultiplicity w = 8
  low : ∀ x, x ≠ z → x ≠ w → f.rootMultiplicity x ≤ 1

theorem Doublet.high (g : Doublet f z w) (i : K) (hi : i ∈ [z,w]) : f.rootMultiplicity i = 8 := by
  simp at hi
  rcases hi with rfl|rfl
  · exact g.first
  exact g.second

theorem Doublet.distinct (g : Doublet f z w) : [0,z,w].Nodup := by
  rw [List.nodup_cons]
  exact ⟨fun hi => by have := g.high 0 hi; rw [g.zero] at this; contradiction,by simp [g.ne]⟩

variable [CharZero K] [IsAlgClosed K]

theorem Doublet.marked (s : Doublet f z w) (h : Face 2 3 3 2 27 P Q f J)
    (ha : Signal P Q z a) (hb : Signal P Q w b)
    (t : Piece P (y K^0*Q) B R 54 30) (hi : i ≤ 3) (he : border B = border P) :
    entry R i 53 = if i = 3 then a+b else 0 := by
  have hh (v) (hv : 0 < f.rootMultiplicity v) (hr : v ∉ [z,w]) :
      Silent P (y K^0*Q) 2 (f.rootMultiplicity v) 30 i v := by
    simp at hr
    have := s.low v hr.1 hr.2
    rw [show f.rootMultiplicity v = 1 by omega]
    rintro x ⟨B,T,ht,he,hx⟩
    by_contra hn
    have := ht.power_weight (by decide) he (by omega : i+2*6 < 30) (hx.trans_ne hn)
      ((h.source.multiple _).centered v) (by decide)
    omega
  have h₀ : f.IsRoot 0 := (rootMultiplicity_pos h.monic.ne_zero).mp (by rw [s.zero]; decide)
  have t' : Piece P (y K^0*Q) B R (2*27) 30 := t
  obtain ⟨g,hg,hv⟩ := t'.gather (he.trans h.first) h.monic h.degree h₀ (by decide)
    (by omega : i < 30) s.distinct (by intro v h₁; rw [s.high v h₁]; decide) hh
  have hv' (v) (ht : v ∈ [z,w]) : Value (center v P) (center v (y K^0*Q)) 16 30 i (g v) := by
    simpa only [s.high v ht] using hv v ht
  change entry R i (2*27-1) = _
  rw [← hg]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    ha _ _ hi _ (hv' _ (by simp)),hb _ _ hi _ (hv' _ (by simp)),pow_zero,one_mul]
  split <;> simp

theorem Relay.cancel (t : Relay P Q f J α β) (s : Doublet f z w)
    (ha : Signal (fromP α P) (fromQ β Q) z a)
    (hb : Signal (fromP α P) (fromQ β Q) w b) : a+b = 0 := by
  by_contra hn
  have ht : Tight (atInfinity 240 P) (atInfinity 360 Q) 1 := by
    apply t.tight (by decide) (by decide)
    intro B L g he
    obtain ⟨R,hR,hL⟩ := g 0 (by decide)
    have h₀ : At 31 (L 0) (α/β*(a+b)) := by
      apply at_of
      intro i hi
      rw [← hL,slice_coeff]
      exact t.carry (by decide) hR he hi (fun hw hu hB => s.marked t.inner ha hb hw hu hB)
    rw [RationalMinors.one]
    change X^31 ∣ L 0 ∧ (L 0).coeff 31 ≠ 0
    refine ⟨?_,h₀.coeff.trans_ne (mul_ne_zero (div_ne_zero t.ha t.hb) hn)⟩
    obtain ⟨p,hp,_⟩ := h₀
    exact ⟨p,hp⟩
  obtain ⟨U,V,h,h₁,h₂⟩ := t.inside (.inl ht)
  exact pair_box h h₁ h₂ s.ne s.first s.second s.low

end J2.Eight360
