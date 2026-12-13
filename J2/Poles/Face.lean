module

public import J2.Poles.Translate
public import J2.Coefficients.Translation

/-! # Normalized crossing equations without a global degree assumption -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial Residue

variable {K : Type*} [Field K] {P Q R : Plane K} {f : Polynomial K} {J z : K}
    {r s D c B γ k : ℕ}

structure Face (r s D c B : ℕ) (P Q : Plane K) (f : Polynomial K) (J : K) : Prop where
  left : 1 < r
  right : r < s
  coprime : Nat.Coprime r s
  dp : 0 < D
  bound : c ≤ (r+s)*D
  monic : f.Monic
  degree : f.natDegree = B
  clock : ∃ S, Clock c D f S 1
  first : border P = f^r
  second : border Q = f^s
  jn : J ≠ 0
  equation : localJac (↑(r*D:ℕ)) (↑(s*D:ℕ)) P Q = MvPolynomial.C J*x K^((r+s)*D-c)

theorem Data.toFace (h : Data r s D c B γ P Q R f J) :
    Face r s D c B P Q f J :=
  ⟨h.left,h.right,h.coprime,h.dp,h.bound,h.monic,h.degree,h.clock,
    h.first,h.second,h.jn,h.equation⟩

namespace Face
variable (h : Face r s D c B P Q f J)
include h

theorem withTable (ht : Table P Q R (r*B) (s*B) γ) :
    Data r s D c B γ P Q R f J :=
  ⟨h.left,h.right,h.coprime,h.dp,h.bound,h.monic,h.degree,h.clock,
    h.first,h.second,h.jn,h.equation,ht⟩

theorem source : Source P Q (r*D) (s*D) c := by
  refine ⟨J,?_⟩
  rw [← Nat.cast_add,← add_mul,← Nat.cast_sub h.bound,Int.toNat_natCast,h.equation]

theorem centered (z : K) :
    localJac (↑(r*D:ℕ)) (↑(s*D:ℕ)) (center z P) (center z Q) =
      MvPolynomial.C J*x K^((r+s)*D-c) := by
  rw [center,localJac_subst_y,h.equation]
  simp [y]

theorem translate (z : K) :
    Face r s D c B (center z P) (center z Q) (f.comp (X+C z)) J := by
  refine ⟨h.left,h.right,h.coprime,h.dp,h.bound,h.monic.comp (monic_X_add_C _) (by simp),
    ?_,?_,?_,?_,h.jn,h.centered _⟩
  · rw [natDegree_comp,natDegree_X_add_C,mul_one,h.degree]
  · obtain ⟨T,hT⟩ := h.clock
    exact ⟨_,hT.translate_one z⟩
  · rw [border_center,h.first,pow_comp]
  · rw [border_center,h.second,pow_comp]

theorem move {u : Polynomial K} (hu : u.eval 0 = 0) :
    Face r s D c B (translateY u P) (translateY u Q) f J := by
  refine ⟨h.left,h.right,h.coprime,h.dp,h.bound,h.monic,h.degree,h.clock,
    (translateY_border hu _).trans h.first,(translateY_border hu _).trans h.second,h.jn,?_⟩
  rw [translateY,localJac_subst_y,h.equation]
  simp [along_dy,y]

theorem at_zero (hz : f.rootMultiplicity 0 = k) (hk : D < c*k) : Chart P Q r s D c k :=
  ⟨h.left,h.right,h.coprime,h.dp,hk,h.bound,Double.Column.starts h.first h.monic.ne_zero hz,
    Double.Column.starts h.second h.monic.ne_zero hz,J,h.jn,h.equation⟩

theorem chart (hz : f.rootMultiplicity z = k) (hk : D < c*k) :
    Chart (center z P) (center z Q) r s D c k := by
  apply (h.translate z).at_zero _ hk
  rw [rootMultiplicity_eq_natTrailingDegree,map_zero,add_zero,comp_X,← rootMultiplicity_eq_natTrailingDegree,hz]

end Face

end J2.Poles
