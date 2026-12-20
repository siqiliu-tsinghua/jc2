module

public import J2.TwinFifteen.Read
public import J2.TwinFifteen.Basis

/-! # The exact two-stage order of a weight at either centre -/

@[expose] public section
noncomputable section
namespace J2.TwinFifteen
open Polynomial Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H G R S T : Plane K} {f L A B : K[X]} {z w a b c J v : K} {i j k n m l N : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem leading_test (h : OrderAt a w k G) :
    ∃ R T : Plane K, ∃ c : K, zoom 1 1 (center a G) = x K^k*R ∧
      test 1 3 w 0 0 R = x K^k*T ∧ border T = C c * X^k ∧ c ≠ 0 := by
  obtain ⟨W,rfl,hw⟩ := h
  let Y := zoom 1 1 (center a W)
  have hl : zoom 1 1 (center a (Cubic.line a w)) = x K*(y K-MvPolynomial.C w) := by
    simp only [Cubic.line,center,zoom,map_sub,map_mul,subst_x,subst_y,subst_C,map_add,pow_one]
    ring
  have ht : test 1 3 w 0 0 (y K-MvPolynomial.C w) = x K*y K := by
    simp [test]
  refine ⟨(y K-MvPolynomial.C w)^k*Y,y K^k*test 1 3 w 0 0 Y,_,?_,?_,?_,hw⟩
  · rw [map_mul,map_pow,map_mul,map_pow,hl,mul_pow,mul_assoc]
  · rw [map_mul,map_pow,ht,mul_pow,mul_assoc]
  rw [map_mul,map_pow,border_y,test_border (by decide) (by decide)]
  rw [show Y = zoom 1 1 (center a W) by rfl,zoom_border (by decide) (by decide),
    border_center,eval_C,eval_comp,eval_add,eval_X,eval_C,zero_add,mul_comm]

theorem before (h : Fork (center a P) (center a Q) H w) (hg : OrderAt a w k G) (hk : k ≤ 6)
    (hi : 3*i < 57+4*k) (hv : Value (center a P) (center a (G*Q)) 30 512 i v) : v = 0 := by
  obtain ⟨R,T,c,hr,ht,_⟩ := leading_test hg
  rw [map_mul] at hv
  exact h.early hr hk ⟨_,ht⟩ hi hv

theorem detected (h : Fork (center a P) (center a Q) H w) (hg : OrderAt a w k G) (hk : k ≤ 4)
    (hi : 3*i = 57+4*k) (hv : Value (center a P) (center a (G*Q)) 30 512 i v) : v ≠ 0 := by
  obtain ⟨R,T,c,hr,ht,hb,hc⟩ := leading_test hg
  rw [map_mul] at hv
  rintro rfl
  exact h.nonzero hr ht hb hc hk hi hv

omit [CharZero K] [IsAlgClosed K] in
theorem Scene.pair (h : Scene P Q f J z) (hm : Read P G P 60 512 A) (hi : i < 512) :
    ∃ u v, Value (center 0 P) (center 0 G) 30 512 i u ∧
      Value (center z P) (center z G) 30 512 i v ∧ A.coeff i = u+v := by
  obtain ⟨R,hR,rfl⟩ := hm
  have ht : AtIndex P G (30+30) 512 i ((slice R 59).coeff i) :=
    ⟨_,_,hR,(slice_coeff ..).symm⟩
  apply ht.split (by decide) (by decide) hi one_ne_zero h.apart.symm
  rw [h.first,two_roots h.monic h.apart h.degree h.inner h.outer,map_one,one_mul,map_zero,
    sub_zero,mul_pow,← pow_mul,← pow_mul]

end J2.TwinFifteen
