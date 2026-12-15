module

public import J2.SexticClock.Row

/-! # A determinant obstruction to three simultaneous quadratic reductions -/

@[expose] public section
noncomputable section
namespace J2.SexticClock

variable {K L : Type*} [CommRing K] [CommRing L] {a b k : K} {P Q R U : Row K}

/-- Multiply an affine form by the first or second unknown and replace
the three quadratic monomials by their prescribed affine expressions. -/
def mulA (P Q : Row K) (k : K) (U : Row K) :=
  ((P.scale U.u).add (Q.scale U.v)).add ⟨k*U.t,0,0⟩

def mulB (Q R : Row K) (k : K) (U : Row K) :=
  ((Q.scale U.u).add (R.scale U.v)).add ⟨0,k*U.t,0⟩

def overlap (P Q R : Row K) (k : K) (U W : Row K) :=
  (mulB Q R k U).sub (mulA P Q k W)

def test (P Q R : Row K) (k : K) :=
  let F := overlap P Q R k P Q
  let G := overlap P Q R k Q R
  Row.det F G (mulB Q R k F)

theorem mulA_map (P Q U : Row K) (k : K) (φ : K →+* L) :
    (mulA P Q k U).map φ = mulA (P.map φ) (Q.map φ) (φ k) (U.map φ) := by
  simp only [mulA,Row.add,Row.scale,Row.map,map_add,map_mul,map_zero]

theorem mulB_map (Q R U : Row K) (k : K) (φ : K →+* L) :
    (mulB Q R k U).map φ = mulB (Q.map φ) (R.map φ) (φ k) (U.map φ) := by
  simp only [mulB,Row.add,Row.scale,Row.map,map_add,map_mul,map_zero]

theorem overlap_map (P Q R U W : Row K) (k : K) (φ : K →+* L) :
    (overlap P Q R k U W).map φ =
      overlap (P.map φ) (Q.map φ) (R.map φ) (φ k) (U.map φ) (W.map φ) := by
  rw [overlap,Row.map_sub,mulA_map,mulB_map,overlap]

theorem test_map (P Q R : Row K) (k : K) (φ : K →+* L) :
    φ (test P Q R k) = test (P.map φ) (Q.map φ) (R.map φ) (φ k) := by
  simp only [test,Row.det_map,mulB_map,overlap_map]

theorem evalA (h : P.atPair a b = k*a^2) (g : Q.atPair a b = k*a*b) (U : Row K) :
    (mulA P Q k U).atPair a b = k*a*U.atPair a b := by
  rw [mulA,Row.at_add,Row.at_add,Row.at_scale,Row.at_scale,h,g]
  unfold Row.atPair
  ring

theorem evalB (g : Q.atPair a b = k*a*b) (f : R.atPair a b = k*b^2) (U : Row K) :
    (mulB Q R k U).atPair a b = k*b*U.atPair a b := by
  rw [mulB,Row.at_add,Row.at_add,Row.at_scale,Row.at_scale,g,f]
  unfold Row.atPair
  ring

theorem test_zero (h : P.atPair a b = k*a^2) (g : Q.atPair a b = k*a*b)
    (f : R.atPair a b = k*b^2) : test P Q R k = 0 := by
  have hu : (overlap P Q R k P Q).atPair a b = 0 := by
    rw [overlap,Row.at_sub,evalA h g,evalB g f,h,g]
    ring
  have hv : (overlap P Q R k Q R).atPair a b = 0 := by
    rw [overlap,Row.at_sub,evalA h g,evalB g f,g,f]
    ring
  exact Row.singular _ _ _ hu hv (by rw [evalB g f,hu,mul_zero])

end J2.SexticClock
