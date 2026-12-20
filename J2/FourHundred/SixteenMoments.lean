module

public import J2.TripleSixteen.Input
public import J2.Residue.FirstIndex
public import J2.PowerTrace.Side

/-! # Three inner moments read at consecutive indices of the parent -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.Sixteen
open Polynomial Residue Poles Cluster TripleSixteen

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R G : Plane K} {f g : K[X]} {a b J L v : K} {i j : ℕ}

/-- A degree twenty parent with the chosen sixteenfold point at zero. -/
structure Step (P Q R : Plane K) (f g : K[X]) (J L a b : K) : Prop where
  data : Data 3 4 20 4 20 6 P Q R f J
  main : f.rootMultiplicity 0 = 16
  other : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 4
  first : Bound (inward 1 1) P (-48)
  second : Bound (inward 1 1) Q (-64)
  left : a ≠ 0
  right : b ≠ 0
  child : Face 3 4 4 3 16 (MvPolynomial.C a*focus 1 1 48 P)
    (MvPolynomial.C b*focus 1 1 64 Q) g L
  orders : SimpleOrTriple g

namespace Step

variable (t : Step P Q R f g J L a b)
include t

theorem select (hi : i ≤ 24) (hv : AtIndex P (G*Q) 60 180 i v) :
    Value P (G*Q) 48 180 i v := by
  obtain ⟨B,W,hW,rfl⟩ := hv
  have hb := hW.border_of_degree (by decide) (t.data.monic.pow 3)
    (by rw [natDegree_pow,t.data.degree]) one_ne_zero (by rw [map_one,one_mul,t.data.first])
  have h := hW.select_power (z := 0) (k := 48)
    (by rw [hb,order_pow t.data.monic.ne_zero,t.main]) (by decide) (by decide)
    (i := i) (by omega) (t.data.source.multiple G) (by
      intro z hz _
      rw [hb,order_pow t.data.monic.ne_zero]
      have hm := t.other z hz
      constructor
      · omega
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (show (↑(3*20:ℕ):ℤ)+i-↑(4*20:ℕ) ≤ 4 by omega) (by omega)) (by omega))
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using h

theorem low (hj : j < 2) (hi : i ≤ 21+j)
    (hv : AtIndex P (vertical (X^j)*Q) 60 180 i v) : v = 0 := by
  by_contra hn
  have hx := t.select (by omega) hv
  rw [map_pow,vertical_X,← pow_one Q] at hx
  obtain ⟨l,W,hl,hw⟩ := hx.power_child hn (by decide) (by decide : 0 < 1)
    (by decide : 0 < 1) (n := 64) t.second t.first (l := j)
    (by rw [map_pow,show zoom 1 1 (y K) = x K^1*y K from subst_y _ _,mul_pow,pow_one]
        exact dvd_mul_right _ _) (M := 40) (by omega)
  rw [pow_one] at hw
  have hs := hw.scale t.left b
  rw [mul_left_comm] at hs
  exact (mul_ne_zero (div_ne_zero t.right t.left) hn)
    (TripleSixteen.early t.child t.orders (by decide) (by omega) hs)

theorem test (hj : j < 3) :
    Test (MvPolynomial.C a*focus 1 1 48 P) (MvPolynomial.C b*focus 1 1 64 Q) 48 40 5 j := by
  have ht : AtIndex P (vertical (X^j)*Q) 60 180 (22+j) 0 := by
    refine MomentOrder.top_test t.data.table (by decide) (by decide) t.data.source
      (by decide) (E' := 300) rfl (F' := 400) rfl (by decide)
      (natDegree_X_pow _) (monic_X_pow _) (by omega) ?_
    intro p hp i hi
    exact ⟨X^p,monic_X_pow _,natDegree_X_pow _,fun _ => t.low (by omega) (by omega)⟩
  have hv := t.select (by omega) ht
  rw [map_pow,vertical_X,← pow_one Q] at hv
  have hw := hv.weighted_child (by decide) (by decide : 0 < 1) (by decide : 0 < 1)
    (n := 64) t.first t.second (M := 40) (j := 5) (by omega) (by omega)
  refine ⟨y K^j,0,by simp,fun _ => rfl,?_⟩
  simpa only [pow_one] using hw.normalize_child t.left b

end Step

end J2.FourHundred.Sixteen
