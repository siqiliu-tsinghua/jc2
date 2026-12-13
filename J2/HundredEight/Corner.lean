module

public import J2.HundredEight.Outer
public import J2.NinetyNine.EightEnd

/-! # Closing both (24,9) branches in degree 108 -/

@[expose] public section
noncomputable section
namespace J2.HundredEight

open NinetyNine
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H : Plane K} {z J : K} {f W : Polynomial K} {A b k : ℕ}

theorem Pair.no_eight (h : Pair 8 P Q f W J) (hp : Bound (dir 1 4) P 78) : False := by
  obtain ⟨U,V,R,hR,hy,hy',hx,hx'⟩ := h.support hp
  have ht := hR.eight.1
  exact hR.no_box ⟨hy,hy',hx,hx',by simpa using ht.first,by simpa using ht.second⟩

theorem exclude24 (h : Branch P Q H z 36 2 3 24 9 3 1 3 2 k)
    (w : Normal P Q 2 3 A b) (hg : A+b = 36) (hk : k = 6 ∨ k = 8) : False := by
  obtain ⟨_,_,_,_,_,hr,hp⟩ := input h (normal h w hg)
  rcases hk with rfl|rfl
  · exact hr.no_six hp
  · exact hr.no_eight hp

end J2.HundredEight
