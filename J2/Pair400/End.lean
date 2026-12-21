module

public import J2.Pair400.Fixed
public import J2.FourHundred.Table

/-! # 四百次第十六条路径的排除 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R S T H : Plane K}
    {a b c d e t z w J : K} {f g p q : K[X]} {i j m n l r s k : ℕ}

variable [CharZero K]

theorem Bridge.side (hp : Bridge P R 3 d p) (hq : Bridge Q S 4 d p)
    (hd : d ≠ 0) (hu : p.eval 0 ≠ 0) (hj : jac P Q = MvPolynomial.C J) :
    Side (faceSide d 3 R) (faceSide d 4 S) (-p.eval 0/d) (source d J) :=
  ⟨hp.band hd,hq.band hd,(hp.bounds hd).2.1,(hq.bounds hd).2.1,
    hp.depth hd hu,div_ne_zero (neg_ne_zero.mpr hu) hd,
    (hp.band hd).rows0 (hq.band hd) (rotated hd hp hq hj)⟩

omit [CharZero K] in
theorem translate_jac (d : K) (hj : jac P Q = MvPolynomial.C J) :
    jac (translateX d P) (translateX d Q) = MvPolynomial.C J := by
  rw [translateX,jac_subst,hj,subst_C,jac_y]
  simp

theorem exclude [IsAlgClosed K] (h : Route16 P Q H z) : False := by
  obtain ⟨d,p,R,S,hd,hu,hv,hp,hq⟩ := bridge h
  obtain ⟨J,hJ,hj⟩ := h.minimal.keller
  have ha := hp.side hq hd hu hj
  have hb := hp.other.side hq.other (neg_ne_zero.mpr hd)
    (by simpa using hv) (translate_jac d hj)
  rw [show source (-d) J = source d J by simp only [source,inv_neg]; ring] at hb
  have hp' := (hp.bounds hd).2.2
  have he := ha.symmetry hb (source_ne hd hJ) hp' (hq.bounds hd).2.2
  exact fixed_contra ha.left (hp'.trans he.symm) (source_ne hd hJ) (rotated hd hp hq hj)

end J2.Pair400

namespace J2.FourHundred

theorem track16 {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K} (h : Routed P Q H z 3 4 90 10 45 10 5 1 5 4 9
      ⟨45,5,[]⟩) : False :=
  Pair400.exclude h

end J2.FourHundred
