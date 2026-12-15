module

public import J2.LightEight.Vanish

/-! # Products of linear probes and their two corrected coefficients -/

@[expose] public section
noncomputable section
namespace J2.LightEight
open Poles Residue DoubleSeven
open Polynomial hiding C

variable {K : Type*} [Field K]
    {P Q H R S T Z U V : Plane K} {f g p q M : K[X]} {J u z a b c v w : K}
    {i j d n m B k l : ℕ}
    {G V' D N' : Plane K} {κ μ τ : K} {r t N : ℕ}
open MvPolynomial (C)

def bar (z w : K) := y K-C w-C z*x K
def pair (a c u : K) := bar a c*bar 0 u-C (c*u)
def slope (a b κ : K) := (b-a)*b*κ
def shift (a b c u w κ μ : K) := (b-a)*b*μ+((b-a)*(w-u)+b*(w-c))*κ
def extra (a b c u w τ v : K) := pair a c u*bar b w-C τ*x K-C v

theorem bar_bound (a c : K) : Bound (dir 1 1) (bar a c) 1 :=
  ((bound_y K _).sub ((bound_C _ _).mono (by decide))).sub ((bound_x K _).C_mul _)

theorem pair_bound (a c u : K) : Bound (dir 1 1) (pair a c u) 2 :=
  ((bar_bound a c).mul (bar_bound 0 u)).sub ((bound_C _ _).mono (by decide))

theorem extra_bound (a b c u w τ v : K) : Bound (dir 1 1) (extra a b c u w τ v) 3 :=
  (((pair_bound a c u).mul (bar_bound b w)).sub
    (((bound_x K _).C_mul _).mono (by decide))).sub ((bound_C _ _).mono (by decide))

theorem read_x (j : ℕ) : reindex (dir 1 1) (↑(j+1:ℕ)) 1 (x K) = x K^j := by
  simpa using reindex_xy (dir 1 1) (↑(j+1:ℕ)) 1 0 (1:K)

theorem read_bar (a c : K) :
    reindex (dir 1 1) 1 1 (bar a c) = y K-C c*x K-C a := by
  have hx : reindex (dir 1 1) 1 1 (x K) = 1 := by simpa using read_x (K := K) 0
  have hy : reindex (dir 1 1) 1 1 (y K) = y K := by
    simpa using reindex_xy (dir 1 1) 1 0 1 (1:K)
  rw [bar,map_sub,map_sub,hy,reindex_C,reindex_C_mul,hx,mul_one,show (1:ℤ).toNat = 1 by decide,pow_one]

theorem read_pair (a c u : K) : reindex (dir 1 1) 2 1 (pair a c u) =
    (y K-C c*x K-C a)*(y K-C u*x K)-C (c*u)*x K^2 := by
  rw [pair,map_sub,show (2:ℤ) = 1+1 by decide,(bar_bound _ _).reindex_mul (bar_bound _ _),
    read_bar,read_bar,map_zero,sub_zero,reindex_C]
  rfl

theorem heavy_bar (a c : K) : Cost (heavy a c) 1 (bar a c) 1 (-1) := by
  refine ⟨bar_bound a c,2,by decide,y K,?_⟩
  rw [view,Nat.cast_one,read_bar,map_sub,map_sub,map_mul,heavy_position,heavy_x,fix,fix]
  ring

theorem light_bar (b w κ μ : K) : Cost (light b w κ μ) 8 (bar b w) 1 (-8) := by
  refine ⟨bar_bound b w,16,by decide,tail κ μ,?_⟩
  rw [view,Nat.cast_one,read_bar,map_sub,map_sub,map_mul,light_position,light_x,fix,fix]
  ring

theorem heavy_C (z w c : K) (j : ℕ) : Cost (heavy z w) 1 (C c) j 0 := by
  refine ⟨(bound_C _ _).mono (by omega),j,by omega,C c,?_⟩
  rw [view,reindex_C,Int.toNat_natCast,map_mul,map_pow,heavy_x,fix,mul_comm]

theorem heavy_pair (a c u : K) :
    Cost (heavy a c) 1 (pair a c u) 2 0 ∧ Cost (heavy 0 u) 1 (pair a c u) 2 0 := by
  constructor
  · exact ((heavy_bar a c).mul (Cost.free _ _ (j := 1) (bar_bound 0 u))).sub (heavy_C _ _ _ _)
  · exact ((Cost.free _ _ (j := 1) (bar_bound a c)).mul (heavy_bar 0 u)).sub (heavy_C _ _ _ _)

theorem heavy_extra (a b c u w τ v : K) (h : Cost (heavy z κ) 1 (pair a c u) 2 0) :
    Cost (heavy z κ) 1 (extra a b c u w τ v) 3 1 := by
  have hx : Cost (heavy z κ) 1 (C τ*x K) 3 1 := by
    refine ⟨((bound_x K (dir 1 1)).C_mul _).mono (by decide),2,by decide,C τ,?_⟩
    rw [view,reindex_C_mul,read_x 2,map_mul,fix,map_pow,heavy_x,mul_comm]
  exact ((h.mul (Cost.free _ _ (j := 1) (bar_bound b w))).sub hx).sub
    ((heavy_C _ _ _ _).mono (by decide))

end J2.LightEight
