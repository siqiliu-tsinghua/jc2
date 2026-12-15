module

public import J2.OuterFour.System
public import J2.Variation.Agree

/-! # Express the complete fourfold terminal test on the four polynomials in the square variable -/

@[expose] public section
noncomputable section
namespace J2.OuterFour
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K]
    {P Q R T U V W : Plane K} {J a b z c d s l t w : K}
    {p q e g N A B F L D M f u v h : K[X]} {m n k i j : ℕ}

open Good Variation

open SevenPairs

def row (f u v h : K[X]) : ℕ → K[X]
  | 0 => (expand K 2 f)^3
  | 1 => 3*(expand K 2 f)^2*(X*expand K 2 u)
  | 2 => 3*expand K 2 f*((X*expand K 2 u)^2+expand K 2 v)
  | 3 => (X*expand K 2 u)^3+6*(X*expand K 2 u)*expand K 2 v+3*X*expand K 2 h
  | _ => 0

def atRoot (z : K) (p : K[X]) := p.comp (X+C z)

def read (z : K) (f u v h : K[X]) : Values K :=
  fun k i => (atRoot z (row f u v h k)).coeff (baseDegree k+i)

structure Test (f u v h : K[X]) (z J r : K) : Prop where
  low : ∀ k ≤ 3, ∀ i < baseDegree k, (atRoot z (row f u v h k)).coeff i = 0
  angle : End (read z f u v h) (Variation.leading z (expand K 2 f)) J r

theorem row_eq (e : Physical.Root P f u v h) (hk : k ≤ 3) (z : K) :
    coeffX (center z P) k = atRoot z (row f u v h k) := by
  rw [coeffX_center,atRoot]
  congr 1
  interval_cases k
  · exact (coeffX_zero P).trans e.zero
  · exact e.one
  · exact e.two
  exact e.three

theorem Split.test [CharZero K] [IsAlgClosed K] (e : Split g L j) (S : Stage P Q a g)
    (hf : stem a g = expand K 2 f) (hr : Physical.Root (lower P) f u v h)
    (hj : localJac 6 8 (lower P) (upper Q) = MvPolynomial.C J*x K^9) (hn : J ≠ 0)
    (hz : g.rootMultiplicity z = 4) :
    ∃ r : K, r ≠ 0 ∧ Test f u v h z J r := by
  have hc := S.child z 4 hz (by decide)
  have ht := TwoHundred.central_tie hc
  obtain ⟨w,_,hw⟩ := e.root (n := 1) (.inl rfl)
  obtain ⟨r,hr',hc'⟩ := terminal (a := w) hc ht S.first S.second (by rw [S.ord,hz])
    (by rw [S.ord,hw]) (by rw [S.sd]; decide) hj hn
  rw [hf] at hc'
  refine ⟨r,hr',?_,hc'.congr ?_⟩
  · intro k hk i hi
    rw [← row_eq hr hk]
    exact Variation.vanish ht.first hi
  intro k hk i
  rw [Variation.table,row_eq hr hk,read]

theorem atRoot_scale (d z : K) (p : K[X]) :
    atRoot z (Good.dilate d p) = Good.dilate d (atRoot (d*z) p) := by
  change (p.comp (C d * X)).comp (X+C z) = (p.comp (X+C (d*z))).comp (C d * X)
  simp only [comp_assoc,mul_comp,
    add_comp,C_comp,X_comp,map_mul,mul_add]

theorem expand_scale (s d : K) (f : K[X]) :
    expand K 2 (scale s d f) = C s*Good.dilate d (expand K 2 f) := by
  rw [scale,map_mul,expand_C,expand_eq_comp_X_pow,expand_eq_comp_X_pow]
  congr 1
  change (f.comp (C (d^2) * X)).comp (X^2) = (f.comp (X^2)).comp (C d * X)
  simp only [comp_assoc,mul_comp,C_comp,X_comp,pow_comp,
    mul_pow,map_pow]

theorem row_scale (f u v h : K[X]) (s l d : K) (hk : k ≤ 3) :
    row (scale s d f) (scale (s*l*d^4) d u) (scale (s^2*l^2*d^6) d v)
        (scale (s^3*l^3*d^10) d h) k =
      C (s^3*l^k*d^(3*k))*Good.dilate d (row f u v h k) := by
  interval_cases k <;>
    simp only [row,expand_scale,map_mul,map_add,map_pow,map_ofNat,Good.dilate_X] <;> ring

theorem leading_scale (f : K[X]) (s d z : K) :
    Variation.leading z (expand K 2 (scale s d f)) =
      s*d^4*Variation.leading (d*z) (expand K 2 f) := by
  rw [expand_scale,Variation.leading,mul_comp,C_comp,coeff_C_mul]
  change s*(atRoot z (Good.dilate d _)).coeff 4 = _
  rw [atRoot_scale,coeff_dilate]
  unfold atRoot Variation.leading
  ring

theorem Test.rescale {r : K} (e : Test f u v h (d*z) J r) (hs : s ≠ 0) (hl : l ≠ 0)
    (hd : d ≠ 0) :
    Test (scale s d f) (scale (s*l*d^4) d u) (scale (s^2*l^2*d^6) d v)
      (scale (s^3*l^3*d^10) d h) z ((s*d^4)^7*l^9*J) (l*r) := by
  have hr (k : ℕ) (hk : k ≤ 3) (i : ℕ) :
      (atRoot z (row (scale s d f) (scale (s*l*d^4) d u) (scale (s^2*l^2*d^6) d v)
        (scale (s^3*l^3*d^10) d h) k)).coeff i =
      (s^3*l^k*d^(3*k))*((atRoot (d*z) (row f u v h k)).coeff i*d^i) := by
    rw [row_scale _ _ _ _ _ _ _ hk,atRoot,mul_comp,C_comp,coeff_C_mul]
    rw [← atRoot,atRoot_scale,coeff_dilate]
  refine ⟨?_,?_⟩
  · intro k hk i hi
    rw [hr k hk,e.low k hk i hi,zero_mul,mul_zero]
  rw [leading_scale]
  apply (e.angle.rescale d (mul_ne_zero hs (pow_ne_zero _ hd)) hl).congr
  intro k hk i
  rw [Variation.change,read,read,hr k hk]
  rw [pow_add]
  have he : d^(3*k)*d^(baseDegree k) = d^12 := by
    rw [← pow_add,show 3*k+baseDegree k = 12 by unfold baseDegree; omega]
  linear_combination -s^3*l^k*d^i*(atRoot (d*z) (row f u v h k)).coeff (baseDegree k+i)*he

end J2.OuterFour
