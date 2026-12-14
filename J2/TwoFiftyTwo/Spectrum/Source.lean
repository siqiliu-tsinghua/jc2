module

public import J2.TwoFiftyTwo.Spectrum.Line
public import J2.TwoRoots.Differential

/-! # The Jacobian on the polynomial section -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Spectrum
open MvPolynomial TwoRoots Residue

variable {K : Type*} [Field K] {P Q H U V : Plane K} {r m : ℕ}
    {z β c d J : K}
    {a e : K} {L : Type*} [Field L] {u v : L}
    {T D R : Plane K}

def ratioJac (D R : Plane K) := D*pderiv 1 R-x K*jac D R

theorem lifted (D T : Plane K) :
    x K^3*ratioJac D (D^2*T) =
    D^2*(ratioJac D (x K^3*T)-pderiv 1 D*(x K^3*T)) := by
  simp only [ratioJac,jac,pderiv_mul,pderiv_pow,
    show pderiv 0 (x K) = 1 by simp [x],show pderiv 1 (x K) = 0 by simp [x]]
  norm_num
  ring

theorem source_aux (c d β : K) (U : Plane K) :
    let D := U*(U+C d*x K)
    let R := (U+C d*x K)*(1+C β*U)+C c*x K
    ratioJac D R-pderiv 1 D*R = -D*pderiv 1 U := by
  dsimp only
  simp only [ratioJac,jac,pderiv_mul,map_add,pderiv_C,Derivation.map_one_eq_zero,
    show pderiv 0 (x K) = 1 by simp [x],show pderiv 1 (x K) = 0 by simp [x]]
  ring

theorem Fit.source (h : Fit β a c d e) :
    ratioJac (den a c d e) (second β a c d e) = -(den a c d e)^3 := by
  have hl : pderiv 1 (line a c e) = x K^3 := by simp [line,x,y]
  have he := source_aux c d β (line a c e)
  dsimp only at he
  rw [h.regular,hl,← den] at he
  apply mul_left_cancel₀ (pow_ne_zero 3 (show x K ≠ 0 from X_ne_zero _))
  rw [second,lifted,he]
  ring

theorem ratio_deriv (hd : embed K D ≠ 0) (i : Fin 2) :
    Differential i (embed K (x K)/embed K D)
      (embed K (pderiv i (x K)*D-x K*pderiv i D)/embed K D^2) := by
  refine ⟨x K,D,hd,(mul_div_cancel₀ _ hd).symm,?_⟩
  rw [map_sub,map_mul,map_mul]
  field_simp
  ring

theorem ratio_source (hd : embed K D ≠ 0) (hj : jac P Q = C J)
    (hp : embed K U = atPair (base K) (embed K (x K)/embed K D) (embed K R) P)
    (hq : embed K V = atPair (base K) (embed K (x K)/embed K D) (embed K R) Q) :
    D^2*jac U V = C J*ratioJac D R := by
  have deriv (S W : Plane K)
      (he : embed K W = atPair (base K) (embed K (x K)/embed K D) (embed K R) S) (i : Fin 2) :=
    ((ratio_deriv hd i).chain (Differential.of_poly i R) S).read he
  apply inj K
  have hh := congrArg (atPair (base K) (embed K (x K)/embed K D) (embed K R)) hj
  rw [jac,map_sub,map_mul,map_mul,at_C] at hh
  change _ = embed K (C J) at hh
  simp only [ratioJac,jac,map_mul,map_sub,map_pow,deriv _ _ hp,deriv _ _ hq,
    show pderiv 0 (x K) = 1 by simp [x],show pderiv 1 (x K) = 0 by simp [x],map_zero,map_one]
  rw [← hh]
  field_simp
  ring

theorem Fit.jac (h : Fit β a c d e) (hj : jac P Q = C J)
    (hp : embed K U = evaluation β a c d e P) (hq : embed K V = evaluation β a c d e Q) :
    jac U V = C (-J)*den a c d e := by
  have hn := h.nonzero
  have hx : den a c d e ≠ 0 := fun hv => hn (by rw [hv,map_zero])
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [ratio_source hn hj hp hq,h.source,map_neg]
  ring

end J2.TwoFiftyTwo.Spectrum
