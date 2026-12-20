module

public import J2.ThreeNinetyOne.Eleven.Mean

/-! # Both tests vanish at the reverse end -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open MvPolynomial Residue

variable {K : Type*} [Field K]
    {P Q R S T : Plane K} {a b c d e s β J u v : K} {m n i j k t : ℕ}

theorem value_shift (h : Value (center a P) (center a Q) 24 200 i v) (b c : K) :
    Value (subst (x K) (arc c b a) P) (subst (x K) (arc c b a) Q) 24 200 i v := by
  have hv := (h.shift (by decide) (by decide : 0 < 1) b).shift
    (by decide) (by decide : 0 < 2) c
  simpa only [center,subst_subst,subst_x,subst_y,map_add,map_mul,map_pow,subst_C,
    shiftY,arc,pow_one] using hv

theorem vanish_side (hp : Bound (dir 1 2) P 96) (hq : Bound (dir 1 2) Q (m*2:ℤ))
    (hw : Bound (dir 1 (-1)) (subst (x K) (arc a b c) P) 24)
    (hs : Bound (dir 1 (-1)) (subst (x K) (arc a b c) Q) (m*2-n:ℤ))
    (h : Value (center a (invert 2 48 P)) (center a (invert 2 m Q)) 24 200 i v)
    (hn : n ≤ 128) (hi : i+69 < n) : v = 0 := by
  have hz := flip_bound (m := 48) (n := 72) hp hw
  have he := flip_bound hq hs
  have hv := value_shift h b c
  by_contra hh
  have := hv.zoom_min (n := n) (a := 3) (b := 1) hh (by decide) (by decide)
    (by decide) hz (by rw [zoom_eq he]; exact dvd_mul_right _ _) (by omega)
  omega

theorem vanish_test (hp : Bound (dir 1 2) P 96) (ht : Table P T S 48 m 2) (ha : d ≠ a)
    (h₁ : Window P Q a b c) (h₂ : Window P Q d e s)
    (ht₁ : Bound (dir 1 (-1)) (subst (x K) (arc a b c) T) (m*2-n:ℤ))
    (ht₂ : Bound (dir 1 (-1)) (subst (x K) (arc d e s) T) (m*2-n:ℤ))
    (hn : n ≤ 128) (he : i+j+47*2 = m*2) (hi : j+69 < n) : entry S i 47 = 0 := by
  have hr : AtIndex (invert 2 48 P) (invert 2 m T) (24+24) 200 j (entry S i 47) :=
    ⟨_,_,ht.reverse 200,ht.reverse_entry he⟩
  have hb := reverse_border hp ht.monic ha h₁ h₂
  obtain ⟨u,v,hu,hv,hh⟩ := hr.split (t := 1) (z := a) (w := d)
    (by decide) (by decide) (by omega) one_ne_zero ha.symm (by rw [map_one,one_mul,hb])
  have hq : Bound (dir 1 2) T (m*2:ℤ) := ht.second
  rw [hh,vanish_side hp hq h₁.1 ht₁ hu hn hi,vanish_side hp hq h₂.1 ht₂ hv hn hi,add_zero]

theorem vanish (hp : Bound (dir 1 2) P 96) (ht : Table P Q R 48 60 2) (ha : d ≠ a)
    (h₁ : Window P Q a b c) (h₂ : Window P Q d e s) (hi : i = 6 ∨ i = 7) :
    entry R i 47 = 0 :=
  vanish_test (n := 90) (j := 26-i) hp ht ha h₁ h₂ h₁.2 h₂.2 (by decide) (by omega) (by omega)

theorem vanish_second (hp : Bound (dir 1 2) P 96)
    (ht : Table P (test a b c d e s*Q) S 48 62 2) (ha : d ≠ a)
    (h₁ : Window P Q a b c) (h₂ : Window P Q d e s) :
    entry S 7 47 = 0 := by
  refine vanish_test (n := 93) (j := 23) hp ht ha h₁ h₂ ?_ ?_ (by decide)
    (by decide) (by decide)
  · rw [map_mul]
    exact (test_side a b c d e s).mul h₁.2
  rw [test_swap,map_mul]
  exact (test_side d e s a b c).mul h₂.2

end J2.ThreeNinetyOne.Eleven
