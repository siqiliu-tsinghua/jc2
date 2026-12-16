module

public import J2.Eightfold.Full
public import J2.Eightfold.Cancellation
public import J2.Eightfold.Five.Exclude
public import J2.Eightfold.Pole
public import J2.Residue.Ramify

/-! # The first nonzero residue on the finite piece of an eightfold crossing -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q T R : Plane K} {f : Polynomial K} {J z a v : K}
    {B i b : ℕ}

/-- One selected eightfold root. A second one is allowed in degrees 18 and 21. -/
structure Mark (B : ℕ) (f : Polynomial K) (a : K) : Prop where
  size : 8 < B
  zero : f.rootMultiplicity 0 = 1
  here : f.rootMultiplicity a = 8
  orders : ∀ z : K, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 8
  rest : (B = 18 ∨ B = 21) ∨ ∀ z : K, z ≠ a → f.rootMultiplicity z ≤ 1

variable [CharZero K] [IsAlgClosed K]

/-- Vanishing below order three only uses the list of allowed multiplicities. -/
theorem earlier_of_orders (h : Face 2 3 3 2 B P Q f J) (hb : 0 < B)
    (ho : ∀ z : K, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 8)
    (hw : Piece P Q T R (2*B) 30) (hi : i < 3) : entry R i (2*B-1) = 0 := by
  have hm : 0 < 2*B := by omega
  by_contra hn
  obtain ⟨z,k,U,V,hk,_,hz,hv,hu,he⟩ := hw.pole hm (by omega : i < 30) hn
  rw [h.first,order_pow h.monic.ne_zero] at hz
  rcases ho z with hl|hl
  · have ht := hv.weight hk hu (by omega : i+2*6 < 30) he (h.source.centered z) (by omega)
    norm_num at ht
    have := mul_nonpos_of_nonpos_of_nonneg (show (6:ℤ)+i-9 ≤ 0 by omega) (Int.natCast_nonneg k)
    omega
  rw [hl] at hz
  subst k
  have t := tie (h.chart hl (by decide))
  have hh := hv.zoom (by decide) hu (by decide : 0 < 1) (by decide : 0 < 3)
    t.first (by decide : 1*(2*8)+30 ≤ 3*30)
  have hq := t.second
  rw [← Nat.cast_mul] at hq
  rw [zoom_eq hq] at hh
  obtain ⟨S,_,hS⟩ := Piece.unpad (n := 24) (N := 6) hh
  apply he
  rw [← entry_zoom 1 (by decide : 0 < 3),hS,entry_x_pow_mul (by omega)]

theorem earlier (h : Face 2 3 3 2 B P Q f J) (hs : Mark B f a)
    (hw : Piece P Q T R (2*B) 30) (hi : i < 3) : entry R i (2*B-1) = 0 :=
  earlier_of_orders h (by have := hs.size; omega) hs.orders hw hi

theorem third (h : Face 2 3 3 2 B P Q f J) (hs : Mark B f a)
    (hw : Piece P Q T R (2*B) 30) (ht : border T = border P) :
    entry R 3 (2*B-1) ≠ 0 := by
  rcases hs.rest with (h₁|h₁)|h₁
  · exact noncancel18 h hw ht h₁ hs.zero hs.orders hs.here
  · intro he
    obtain ⟨M,G,hg,hc⟩ := chart_of_cancel h hw ht (m := 5) (n := 7) h₁ (by decide) rfl
      hs.zero hs.orders hs.here he
    exact Mother.Five.exclude hg hc
  have ha : a ≠ 0 := by
    have := hs.here
    rintro rfl
    rw [hs.zero] at this
    contradiction
  have h₀ := (rootMultiplicity_pos h.monic.ne_zero).mp
    (show 0 < f.rootMultiplicity 0 by rw [hs.zero]; decide)
  obtain ⟨w,he,hv⟩ := sum_law h hw ht (xs := [a]) h₀ (by simp [Ne.symm ha])
    (by simpa using hs.here) (by simpa using h₁)
  simp at he
  rw [← he]
  exact (hv a (by simp)).nonzero (mul_ne_zero (by norm_num) h.jn)

theorem ramified_third (h : Face 2 3 3 2 B P Q f J) (hs : Mark B f a)
    (hb : 0 < b) (hv : AtIndex (ramify b P) (ramify b Q) (2*B) (b*30) (b*3) v) : v ≠ 0 := by
  obtain ⟨U,V,hw,ht,rfl⟩ := hv.unramify hb (by have := hs.size; omega) (by decide)
    (by rw [h.first]; exact h.monic.pow _) (by rw [h.first,natDegree_pow,h.degree])
  exact third h hs hw ht

end J2.Eightfold
