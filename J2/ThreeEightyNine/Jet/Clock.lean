module

public import J2.ThreeEightyNine.Jet.Readings

/-! # Coefficient check for the normalized differential equation -/

@[expose] public section
namespace J2.ThreeEightyNine.Jet
open Polynomial Eightfold.Mother Check.Wide

def shapeE : Poly :=
  [[],mul midE lastE,minus (merge midE lastE),num 1]

def smallE : Poly := [symbol 7,symbol 11,symbol 13,symbol 17]

def leftE (U : Poly) := padd U (pmul (pmul shapeE shapeE) smallE)
def psub (U V : Poly) := padd U (pmul [minus (num 1)] V)

def errorE (U V D : Poly) :=
  let L := leftE U
  let T := psub (pmul (pmul [num 13] (diff shapeE)) L) (pmul shapeE (diff L))
  let R := psub (pmul T V) (pmul (pmul [num 3] (pmul shapeE L)) (diff V))
  let B := pmul shapeE shapeE
  psub R (padd [mul (num 13) discThirty] (pmul (pmul B B) D))

variable {K : Type*} [Field K] [CharP K 1789] {σ : ℕ → K} {t u v z : K}
  {a b c : Expr} {r : Rules} {n : ℕ}
variable {P Q H : K[X]} {U V D : Poly}

theorem shape_ok (σ : ℕ → K) (t : K) : Models σ t shapeE (shape t) := by
  have h := Models.cons (Means.nil (σ:=σ) (x:=t)) (Models.cons
    ((mid_ok σ t).prod (last_ok σ t)) (Models.cons
    (minus_ok ((mid_ok σ t).add (last_ok σ t))) (Models.atom (Means.num σ t 1))))
  convert h using 1
  · rfl
  simp only [shape,cubic,map_zero,map_neg,map_add,map_mul,Nat.cast_one,map_one]
  ring

omit [CharP K 1789] in
theorem small_ok (σ : ℕ → K) (t : K) :
    Models σ t smallE (small (σ 7) (σ 11) (σ 13) (σ 17)) :=
  .cons (.symbol σ t (by decide : Nat.Prime 7))
    (.cons (.symbol σ t (by decide : Nat.Prime 11))
    (.cons (.symbol σ t (by decide : Nat.Prime 13))
    (.atom (.symbol σ t (by decide : Nat.Prime 17)))))

theorem left_ok (h : Models σ t U P) :
    Models σ t (leftE U) (P+shape t^2*small (σ 7) (σ 11) (σ 13) (σ 17)) := by
  rw [sq]
  exact h.add (((shape_ok σ t).prod (shape_ok σ t)).prod (small_ok σ t))

theorem psub_ok (h : Models σ t U P) (g : Models σ t V Q) :
    Models σ t (psub U V) (P-Q) := by
  simpa [psub,sub_eq_add_neg] using h.add ((Models.atom
    (minus_ok (Means.num σ t 1))).prod g)

theorem error_ok (hr : Valid σ t r) (hU : Models σ t U P) (hV : Models σ t V Q)
    (hD : Models σ t D H) (he : (errorE U V D).all (check 1789 r) = true) :
    clockOp (shape t) (P+shape t^2*small (σ 7) (σ 11) (σ 13) (σ 17)) Q =
      C (13*disc t^30)+shape t^4*H := by
  have hf := shape_ok σ t
  have hl := left_ok hU
  have ht := psub_ok (((Models.atom (Means.num σ t 13)).prod hf.deriv).prod hl)
    (hf.prod hl.deriv)
  have hx := psub_ok (ht.prod hV) (((Models.atom (Means.num σ t 3)).prod
    (hf.prod hl)).prod hV.deriv)
  have hb := hf.prod hf
  have hq := (Models.atom ((Means.num σ t 13).prod (disc_thirty σ t))).add
    ((hb.prod hb).prod hD)
  have hz := (psub_ok hx hq).zero hr (by decide : 1789 ≤ 2048) he
  simpa [clockOp,map_ofNat,show shape t^4 = shape t*shape t*(shape t*shape t) by ring] using
    sub_eq_zero.mp hz

end J2.ThreeEightyNine.Jet
