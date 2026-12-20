module

public import J2.Sixteen400.Cubic
public import J2.Sixteen400.Balance

/-! # The three squared amplitudes over the chosen place -/

@[expose] public section
noncomputable section
namespace J2.Sixteen400
open Polynomial GD Opposite Good IsLocalRing
open scoped Classical

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

variable {x e t r : K} {O : ValuationSubring K}

def grad {K : Type*} [CommRing K] (a x b : K) := a*(3*a^2+2*x*a+b)

def curve {K : Type*} [CommRing K] (a x : K) := a^2*(6*a+2*x)

theorem normalized {g : K → K} (hw : Balance l g) (ha : l.rootMultiplicity a = 1)
    (he : e ≠ 0) (hp : l = X^3+C (e*x)*X^2+C (e^2*b)*X+C (e^3*c)) :
    180*(grad (a/e) x b)^7*(g a)^2 = c^5*(12*grad (a/e) x b+11*curve (a/e) x)^2 := by
  have hs : slope l a = e^3*grad (a/e) x b := by
    rw [hp]
    norm_num [slope,grad,derivative_add,derivative_mul,derivative_pow]
    field_simp
  have ht : bend l a = e^3*curve (a/e) x := by
    rw [hp]
    norm_num [bend,curve,derivative_add,derivative_mul,derivative_pow]
    field_simp
    ring
  have hz : l.eval 0 = e^3*c := by rw [hp]; simp
  have hh := hw.square a ha
  rw [hs,ht,hz] at hh
  apply mul_left_cancel₀ (pow_ne_zero 21 he)
  linear_combination hh

def valid (n m : ℕ) :=
  let u := grad (n:ZMod 199) 40 13
  let v := curve (n:ZMod 199) 40
  180*u^7 ≠ 0 ∧ 180*u^7*m = 115^5*(12*u+11*v)^2

variable [CharP (ResidueField O) 199]

theorem reduce_square {g : K → K} (hw : Balance l g) (ha : l.rootMultiplicity a = 1)
    (he : e ≠ 0) (hp : l = X^3+C (e*x)*X^2+C (e^2*b)*X+C (e^3*c))
    (hx : Red O x 40) (hb : Red O b 13) (hc : Red O c 115)
    (hr : Red O (a/e) n) (ht : valid n m) : Red O ((g a)^2) m := by
  let φ := ZMod.castHom (dvd_refl 199) (ResidueField O)
  have hu : Red O (grad (a/e) x b) (grad (n:ResidueField O) 40 13) :=
    hr.mul ((((Red.ofNat O 3).mul (hr.pow 2)).add (((Red.ofNat O 2).mul hx).mul hr)).add hb)
  have hv : Red O (curve (a/e) x) (curve (n:ResidueField O) 40) :=
    (hr.pow 2).mul (((Red.ofNat O 6).mul hr).add ((Red.ofNat O 2).mul hx))
  apply ((hc.pow 5).mul ((((Red.ofNat O 12).mul hu).add
    ((Red.ofNat O 11).mul hv)).pow 2)).solve ((Red.ofNat O 180).mul (hu.pow 7))
  · simpa only [grad,map_mul,map_pow,map_natCast,map_add,map_ofNat,map_zero] using
      (map_ne_zero_iff φ (ZMod.castHom_injective (ResidueField O))).mpr ht.1
  · exact normalized hw ha he hp
  simpa only [grad,curve,map_mul,map_pow,map_natCast,map_add,map_ofNat] using congrArg φ ht.2

end J2.Sixteen400
