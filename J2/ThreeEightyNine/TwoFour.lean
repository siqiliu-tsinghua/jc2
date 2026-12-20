module

public import J2.ThreeEightyNine.TwoSix

/-! # Excluding the exterior multiplicities 24,24 with central multiplicity 18 -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {n : ℕ} {b c : K} {a : K → Arc K} {w : Arc K} {r : ℕ} {H : Plane K} {F L W : K[X]} {t p : K}

/-- The corrected square now has order at least nine in the square-root
coordinate. Cubing it forces the impossible second-order test. -/
theorem Twin.no_four (g : Twin P Q R T f J A 4) (hf : Mother f F L W c) : False := by
  obtain ⟨b,a,h⟩ := g.charts
  obtain ⟨m⟩ := hf.forms A b
  obtain ⟨t,p,ht,hp⟩ := g.tune h hf m
  obtain rfl : p = 0 := g.uncorrected h hf m ht hp
  have ha := (g.active h hf m ht).2
  have hv : Gains A b a (m.square t) 6 9 0 := by
    refine ⟨m.mid_square t,?_,fun _ _ _ => Van.nil _⟩
    intro z hz
    rw [m.identity,map_add,map_mul,map_mul,map_mul,map_pow,Arc.view_x,← pow_mul]
    exact ((g.ninth h hf m ht hp hz).left _).add
      (((Van.pure 6).left _).mul ((g.gains h hf m).1.main z hz))
  have hj := (m.test_square t).cube.probe g (l:=735) (i:=5) (by decide) (by decide)
  exact g.toThree.cube_test hf _ _ ((hv.pow 3).vanish g h hj (by decide) (.inl ha))

theorem Three.no_two_four (g : Three P Q R T f J 2 4) : False := by
  obtain ⟨A,ha⟩ := g.twin (.inr rfl)
  obtain ⟨F,L,W,c,h⟩ := g.mother
  exact ha.no_four h

end J2.ThreeEightyNine.Eights
