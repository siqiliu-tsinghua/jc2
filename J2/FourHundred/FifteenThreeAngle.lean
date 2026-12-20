module

public import J2.FourHundred.FifteenThreeSplit
public import J2.GD.WeightedSwapped
import J2.FourHundred.FifteenThreeJet3
import J2.FourHundred.FifteenThreeJet4

/-! # The first switched moments on the residual twelvefold angle -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

theorem tip (h : Chart P Q 3 5 5 2 12) : Tie P Q 3 5 12 2 5 := by
  obtain ⟨_,_,path,_,ht⟩ := h.forced (a := 2) (b := 5)
    (by decide +kernel) (by decide) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial h (by decide)
  exact ht

omit [CharZero K] [IsAlgClosed K] in
theorem power_min {a b : ℕ} (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) P (-((a:ℤ)*n)))
    (hq : Bound (inward a b) Q (-((a:ℤ)*m)))
    (hv : Value Q (y K^p*G*P^2) m N i v) (hn : v ≠ 0)
    (ht : a*m+(a*p+a*n*2) ≤ b*N) :
    a*p+a*n*2 ≤ b*i+a*(m-1) := by
  refine hv.zoom_min hn hm ha hb hq ?_ ht
  rw [← Nat.cast_mul] at hp
  rw [map_mul,map_mul,map_pow,show zoom a b (y K) = x K^a*y K from subst_y _ _,
    mul_pow,← pow_mul,map_pow,zoom_eq hp,mul_pow,← pow_mul,pow_add]
  exact mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_right _ _)

theorem tip_min (h : Chart P Q 3 5 5 2 12)
    (hv : Value Q (y K^p*G*P^2) 60 128 j v) (hn : v ≠ 0)
    (hp : p ≤ 10) : 26+2*p ≤ 5*j := by
  have e := tip h
  have := power_min (by decide) e.ap e.bp e.first e.second hv hn (by omega)
  omega

theorem tip_2 (h : Chart P Q 3 5 5 2 12)
    (hv : Value Q (y K^2*P^2) 60 128 6 0) : False :=
  h.weighted_swapped (tip h) FifteenThreeJet3.test (δ := 1) (w := 2) (t := 2)
    (i := 6) (N := 128) rfl (by decide) rfl (by decide) (by decide) (by decide)
    rfl (by decide) (by decide) (by decide) (by decide) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl (by decide) hv

theorem tip_7 (h : Chart P Q 3 5 5 2 12)
    (hv : Value Q (y K^7*P^2) 60 128 8 0) : False :=
  h.weighted_swapped (tip h) FifteenThreeJet4.test (δ := 1) (w := 7) (t := 2)
    (i := 8) (N := 128) rfl (by decide) rfl (by decide) (by decide) (by decide)
    rfl (by decide) (by decide) (by decide) (by decide) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl (by decide) hv

end J2.FourHundred.FifteenThree
