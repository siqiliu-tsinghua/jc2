module

public import J2.ThreeEightyNine.Jet.Arithmetic

/-! # Verifying the three mixed products and the six readings -/

@[expose] public section
namespace J2.ThreeEightyNine.Jet
open Polynomial Eightfold.Mother Check.Wide

structure Rewrites where
  yz : Codes
  yw : Codes
  zw : Codes

def Rewrites.rules (r : Rewrites) : Rules :=
  [(6,load r.yz),(10,load r.yw),(15,load r.zw)]

def crossE (m i j : ℕ) (a b c : Expr) :=
  mul (minus (leadE m)) (merge (mul (subE b c) (symbol i)) (mul (subE a c) (symbol j)))

def Rewrites.test (r : Rewrites) (m : ℕ) :=
  validEq [] (load r.yz) (crossE m 2 3 [] midE lastE) &&
  validEq [] (load r.yw) (crossE m 2 5 [] lastE midE) &&
  validEq [] (load r.zw) (crossE m 3 5 midE lastE [])

def gradE (a b c : Expr) := mul (subE a b) (subE a c)
def curvE (a b c : Expr) := mul (num 2) (merge (subE a b) (subE a c))

def readTest (r : Rules) (U : Poly) (a b c d w : Expr) :=
  let f := gradE a b c
  let g := curvE a b c
  let l := peval a U
  let j := peval a (diff U)
  validEq r (mul l (powE d 3)) discNine &&
  check 1789 r (merge (mul (mul (mul (num 5) f) l) w)
    (mul (mul discE (merge (mul (mul (num 2) g) l) (mul (mul (num 3) f) j))) d))

def readsTest (r : Rules) (U : Poly) (m : ℕ) :=
  readTest r U [] midE lastE (mul denE legE) (merge (slopeE m []) (symbol 2)) &&
  readTest r U midE lastE [] (mul denE armE) (merge (slopeE m midE) (symbol 3)) &&
  readTest r U lastE [] midE (mul (mul (num m) armE) legE) (merge (slopeE m lastE) (symbol 5))

variable {K : Type*} [Field K] [CharP K 1789] {σ : ℕ → K} {t u v z : K}
  {a b c : Expr} {r : Rules} {n : ℕ}
variable {P : K[X]} {U : Poly} {e w : Expr} {d h : K} {m : ℕ}

theorem cross_ok {i j : ℕ} {s : Codes} (hi : Nat.Prime i) (hj : Nat.Prime j)
    (ha : Means σ t a u) (hb : Means σ t b v) (hc : Means σ t c z)
    (h : cross u v z (lead (m:K) t) (σ i) (σ j))
    (he : validEq [] (load s) (crossE m i j a b c) = true) :
    Means σ t (load s) (Check.value σ (i*j)) := by
  rw [Check.value_mul,Check.value_prime _ hi,Check.value_prime _ hj,h]
  exact recode (valid_nil σ t) ((minus_ok (lead_ok σ t m)).prod
    (((sub_ok hb hc).prod (.symbol σ t hi)).add ((sub_ok ha hc).prod (.symbol σ t hj)))) he

theorem Rewrites.valid {g : Rewrites} (h : Mixed (m:K) t (σ 2) (σ 3) (σ 5))
    (he : g.test m = true) : Valid σ t g.rules := by
  simp only [test,Bool.and_eq_true] at he
  have a := cross_ok (by decide : Nat.Prime 2) (by decide : Nat.Prime 3)
    .nil (mid_ok σ t) (last_ok σ t) h.yz he.1.1
  have b := cross_ok (by decide : Nat.Prime 2) (by decide : Nat.Prime 5)
    .nil (last_ok σ t) (mid_ok σ t) h.yw he.1.2
  have c := cross_ok (by decide : Nat.Prime 3) (by decide : Nat.Prime 5)
    (mid_ok σ t) (last_ok σ t) .nil h.zw he.2
  exact Valid.cons a (Valid.cons b (Valid.cons c (valid_nil σ t)))

theorem read_ok (hr : Valid σ t r) (hU : Models σ t U P)
    (ha : Means σ t a u) (hb : Means σ t b v) (hc : Means σ t c z)
    (he : Means σ t e d) (hw : Means σ t w h)
    (ht : readTest r U a b c e w = true) : Reading u v z (disc t) d h P := by
  have hf : Means σ t (gradE a b c) (grad u v z) := (sub_ok ha hb).prod (sub_ok ha hc)
  have hg : Means σ t (curvE a b c) (curv u v z) := by
    simpa [curvE,curv] using (Means.num σ t 2).prod ((sub_ok ha hb).add (sub_ok ha hc))
  have hl := hU.eval ha
  have hj := hU.deriv.eval ha
  simp only [readTest,Bool.and_eq_true] at ht
  refine ⟨by_check hr (hl.prod (pow_ok he 3)) (disc_nine σ t) ht.1,?_⟩
  have hs := ((((Means.num σ t 5).prod hf).prod hl).prod hw).add
    (((disc_ok σ t).prod ((((Means.num σ t 2).prod hg).prod hl).add
      (((Means.num σ t 3).prod hf).prod hj))).prod he)
  simpa using hs.check_ok hr (by decide : 1789 ≤ 2048) ht.2

theorem reads_ok (hr : Valid σ t r) (hU : Models σ t U P)
    (ht : readsTest r U m = true) : Reads (m:K) t (σ 2) (σ 3) (σ 5) P := by
  simp only [readsTest,Bool.and_eq_true] at ht
  exact ⟨read_ok hr hU .nil (mid_ok σ t) (last_ok σ t) ((den_ok σ t).prod (leg_ok σ t))
      ((slope_ok m .nil).add (.symbol σ t (by decide : Nat.Prime 2))) ht.1.1,
    read_ok hr hU (mid_ok σ t) (last_ok σ t) .nil ((den_ok σ t).prod (arm_ok σ t))
      ((slope_ok m (mid_ok σ t)).add (.symbol σ t (by decide : Nat.Prime 3))) ht.1.2,
    read_ok hr hU (last_ok σ t) .nil (mid_ok σ t) (((Means.num σ t m).prod
      (arm_ok σ t)).prod (leg_ok σ t))
      ((slope_ok m (last_ok σ t)).add (.symbol σ t (by decide : Nat.Prime 5))) ht.2⟩

end J2.ThreeEightyNine.Jet
