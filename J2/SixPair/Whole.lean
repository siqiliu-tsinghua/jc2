module

public import J2.SixPair.Back
public import J2.SevenOrbit.Finish

/-! # Excluding the unsplit reverse chart by one order -/

@[expose] public section
noncomputable section
namespace J2.SixPair
open Polynomial Poles Residue Pivot

variable {K : Type*} [Field K] {P Q H T R U V W : Plane K} {f M : K[X]}
  {J a b z u v w : K} {γ i d k : ℕ}

variable [CharZero K] [IsAlgClosed K]

variable {L : Type*} [Field L] [IsAlgClosed L]

namespace Frame

variable (g : Frame 1 P Q R f J)
include g

set_option maxRecDepth 4096 in
theorem compare {n l : ℕ} (h₁ : f.rootMultiplicity 1 = 6)
    (hp : Bound (dir n 1) P 28) (hq : Bound (dir n 1) Q 42) (hn : 0 < n)
    (h : Point K L) (hb : h.AtMost l (h.total 1 (retreat 1 n 28 P) (retreat 1 n 42 Q))) :
    1107 ≤ 489*n+l := by
  have hu : MonicY P 28 := g.table.monic
  have hr : MonicY (retreat 1 n 28 P) 28 :=
    hu.dir_invert (b := 1) hp (by omega)
  have hd : (h.line 1 (retreat 1 n 28 P)).natDegree = 27 := (h.top (m := 27) hr _).1
  have hw := reverse_cross (a := 1) (b := n) (m := 28) (n := 42) (i := 27) (j := 41)
    h hp hq rfl rfl hd
  rw [h.total_cross (by decide : 0 < 1) (base_nz hr.border_degree (by decide))
    (hd.trans (base_degree hr.border_degree).symm),pow_one] at hb
  have ht := SevenOrbit.compare (i := 1) (j := n) (m := 27) (c := 41*27)
    h hu g.equation g.jn (by decide) hn (g.positive h h₁) hb hw
  simpa using ht

omit [CharZero K] [IsAlgClosed K] in
theorem back_degrees {n : ℕ} (hn : 0 < n) (hp : Bound (dir n 1) P 28)
    (hq : Bound (dir n 1) Q 42) :
    (border (retreat 1 n 28 P)).natDegree = 28 ∧
    (border (retreat 1 n 42 Q)).natDegree = 42 := by
  refine ⟨reversed_degree hp hn g.table.monic.border_degree (by decide),
    reversed_degree hq hn ?_ (by decide)⟩
  rw [g.second,natDegree_pow,g.degree]

theorem whole (h₁ : f.rootMultiplicity 1 = 6) (hp : Level (dir 2 1) P 28)
    (ht : tail v P Q = x K^29*T) : False := by
  have hq : Bound (dir 2 1) Q 42 := g.companion (k := 2) (by decide) (by decide) hp
  have hp' : Bound (dir 2 1) P 28 := hp
  obtain ⟨hl,hr⟩ := g.back_degrees (n := 2) (by decide) hp' hq
  obtain ⟨hd,hw⟩ := reversed_tail (n := 2) (e := 0) (l := 26) (i := 0) hp' hq ht
    (g.tail_degree h₁ ht) (by decide) rfl rfl rfl
  have hh := end_degree hd hw
  let U := retreat 1 2 28 P
  let V := retreat 1 2 42 Q
  change (border (delta v 0 U V)).natDegree = 26 at hh
  have hs : Cusp.Short (border U) (border V) 14 := by
    refine ⟨by decide,hl,hr,v,border (delta v 0 U V),?_,by omega,by omega⟩
    simp [delta]
  have he : localJac 0 0 U V = MvPolynomial.C (((-2:ℤ):K)*J)*x K^11 := by
    have h₂ : Bound (inward (-1) (-2)) P 28 := hp'
    have h₃ : Bound (inward (-1) (-2)) Q 42 := hq
    have hx := inward_source h₂ h₃ (show localJac 14 21 P Q = MvPolynomial.C J*x K^29 from g.equation)
    rw [show (-2:ℤ)*14+28 = 0 by decide,show (-2:ℤ)*21+42 = 0 by decide,
      show ((28:ℤ)+42+ -1+ -2*↑(29:ℕ)).toNat = 11 by decide] at hx
    exact hx
  obtain ⟨L,_,_,⟨h⟩⟩ := Pivot.over K
  have hi := Cusp.terminal h hs (d := 10) (by decide) (Pivot.ordinary he)
    (neg_ne_zero.mpr (mul_ne_zero (by norm_num) g.jn))
  have := g.compare (n := 2) h₁ hp' hq (by decide) h hi
  omega

end Frame

end J2.SixPair
