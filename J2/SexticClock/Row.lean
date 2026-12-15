module

public import J2.SexticClock.Expand

/-! # Three affine constraints on two unknown coefficients -/

@[expose] public section
noncomputable section
namespace J2.SexticClock

variable {K L : Type*} [CommRing K] [CommRing L] {a b k : K}

/-- The coefficients of a two-variable affine form, including its constant. -/
structure Row (K : Type*) where
  u : K
  v : K
  t : K

namespace Row
variable (P Q R : Row K)

def atPair (a b : K) := P.u*a+P.v*b+P.t
def map (φ : K →+* L) : Row L := ⟨φ P.u,φ P.v,φ P.t⟩

def add : Row K := ⟨P.u+Q.u,P.v+Q.v,P.t+Q.t⟩
def sub : Row K := ⟨P.u-Q.u,P.v-Q.v,P.t-Q.t⟩
def scale (x : K) : Row K := ⟨x*P.u,x*P.v,x*P.t⟩

theorem at_add (a b : K) : (P.add Q).atPair a b = P.atPair a b+Q.atPair a b := by
  simp only [add,atPair]; ring

theorem at_sub (a b : K) : (P.sub Q).atPair a b = P.atPair a b-Q.atPair a b := by
  simp only [sub,atPair]; ring

theorem at_scale (x a b : K) : (P.scale x).atPair a b = x*P.atPair a b := by
  simp only [scale,atPair]; ring

theorem map_add (φ : K →+* L) : (P.add Q).map φ = (P.map φ).add (Q.map φ) := by
  simp [map,add]

theorem map_sub (φ : K →+* L) : (P.sub Q).map φ = (P.map φ).sub (Q.map φ) := by
  simp [map,sub]

theorem map_scale (x : K) (φ : K →+* L) : (P.scale x).map φ = (P.map φ).scale (φ x) := by
  simp [map,scale]

def det := (Q.u*R.v-Q.v*R.u)*P.t+(R.u*P.v-R.v*P.u)*Q.t+(P.u*Q.v-P.v*Q.u)*R.t

theorem det_map (φ : K →+* L) : φ (det P Q R) = det (P.map φ) (Q.map φ) (R.map φ) := by
  simp [det,map]

theorem singular (h : P.atPair a b = 0) (g : Q.atPair a b = 0) (f : R.atPair a b = 0) :
    det P Q R = 0 := by
  unfold atPair at h g f
  unfold det
  linear_combination (Q.u*R.v-Q.v*R.u)*h+(R.u*P.v-R.v*P.u)*g+(P.u*Q.v-P.v*Q.u)*f

end Row

end J2.SexticClock
