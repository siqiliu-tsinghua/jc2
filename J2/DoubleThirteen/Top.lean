module

public import J2.DoubleThirteen.Ready

/-! # The primitive highest form before moving the parabola -/

@[expose] public section
noncomputable section
namespace J2.DoubleThirteen
open Residue IntegralAxis MvPolynomial
open Octuple380 (curve openChart)
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f : Polynomial K} {a b z J v w u κ t c e : K}
  {i j l k m n p q d N : ℕ}

theorem chart_bound (hp : Bound (dir 1 1) P n) (hg : Grid P 1 2 n) :
    Bound outer (chart 2 n P) n := by
  intro m hm
  have he := inflateX_mem (by decide : 0 < 2) hm
  rw [stretch hg (by decide)] at he
  obtain ⟨d,hd,he⟩ := reindex_hit he
  have ht := hp d hd
  have ha := congrArg (fun u : Exponent => u 0) he
  have hb := congrArg (fun u : Exponent => u 1) he
  simp only [idx_left,idx_right] at ha hb
  rw [wt_dir] at ht ha
  rw [outer,wt_dir]
  omega

theorem chart_profile (hp : Bound (dir 1 1) P n) (hg : Grid P 1 2 n) :
    col (face outer n (chart 2 n P)) = border P := by
  rw [chart,P.as_sum,map_sum,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hh := hp d hd
  have hx := hg d hd
  rw [wt_dir] at hh
  rw [reindex_monomial,deflateX_monomial,face_monomial,idx_left,idx_right]
  have he : ((↑n-wt (dir 1 1) d).toNat / 2 : ℕ)*2 + (d 1:ℤ) = (n:ℤ) - d 0 := by
    rw [wt_dir]
    omega
  by_cases h : d 0 = 0
  · rw [ite_eq_left (by simp only [outer,wt_dir,idx_left,idx_right] at *; omega)]
    simp [monomial_pair,h]
  rw [ite_eq_right (by simp only [outer,wt_dir,idx_left,idx_right] at *; omega)]
  simp [monomial_pair,zero_pow h]

def factor (u : K) : Plane K := y K^2-C u*x K
def binary (a w : K) := y K^5*(factor (a^2)^13*factor w)

theorem factor_hom (u : K) : IsWeightedHomogeneous outer (factor u) 2 := by
  have hy := (isWeightedHomogeneous_X K outer 1).pow 2
  have hx := (isWeightedHomogeneous_C outer u).mul (isWeightedHomogeneous_X K outer 0)
  norm_num [outer] at hy hx
  exact hy.sub hx

theorem binary_hom (a w : K) : IsWeightedHomogeneous outer (binary a w) 33 := by
  have hi := ((isWeightedHomogeneous_X K outer 1).pow 5).mul
    (((factor_hom (a^2)).pow 13).mul (factor_hom w))
  norm_num [outer] at hi
  exact hi

theorem chart_face (hp : Bound (dir 1 1) P n) (hg : Grid P 1 2 n)
    (hf : border P = mother a w^k) (hn : n = k*33) :
    face outer n (chart 2 n P) = binary a w^k := by
  have hb : IsWeightedHomogeneous outer (binary a w^k) n := by
    simpa only [hn,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] using (binary_hom a w).pow k
  apply profile_injective (homogeneous_face ..) hb (by decide : (1:Fin 2) ≠ 0) (by decide)
  change col _ = col _
  rw [chart_profile hp hg,hf]
  simp [binary,factor,mother]

end J2.DoubleThirteen
