module

public import J2.LightEight.Bars

/-! # The corrected cubic gains strictly more than its diagonal degree -/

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

theorem read_extra (a b c u w τ v : K) :
    reindex (dir 1 1) 3 1 (extra a b c u w τ v) =
      reindex (dir 1 1) 2 1 (pair a c u)*(y K-C w*x K-C b)-C τ*x K^2-C v*x K^3 := by
  have hx : reindex (dir 1 1) 3 1 (x K) = x K^2 := by simpa using read_x (K := K) 2
  rw [extra,map_sub,map_sub,reindex_C,reindex_C_mul,hx,show (3:ℤ) = 2+1 by decide,
    (pair_bound _ _ _).reindex_mul (bar_bound _ _),read_bar]
  rfl

def lead (a b : K) := (b-a)*b
def linear (a b c u w : K) := (b-a)*(w-u)+b*(w-c)

theorem pair_expansion (a b c u w κ μ : K) :
    ∃ V : Plane K, view (light b w κ μ) 2 (pair a c u) =
      C (lead a b)+C (linear a b c u w)*x K^8+x K^16*V := by
  refine ⟨(C (b-a)+C b)*tail κ μ+
    (C (w-c)+x K^8*tail κ μ)*(C (w-u)+x K^8*tail κ μ)-C (c*u),?_⟩
  simp only [view,Nat.cast_ofNat,read_pair,map_sub,map_mul,map_pow,light_position,light_x,
    fix,lead,linear,map_add]
  ring

theorem light_extra (a b c u w κ μ : K) :
    Cost (light b w κ μ) 8
      (extra a b c u w (slope a b κ) (shift a b c u w κ μ)) 3 (-1) := by
  obtain ⟨V,hV⟩ := pair_expansion a b c u w κ μ
  refine ⟨extra_bound _ _ _ _ _ _ _,25,by decide,
    C (lead a b)*y K+x K^7*(C (linear a b c u w)*(C μ+x K*y K)+V*tail κ μ),?_⟩
  simp only [view,Nat.cast_ofNat] at hV ⊢
  rw [read_extra,map_sub,map_sub,map_mul,hV]
  have he : light b w κ μ (y K-C w*x K-C b) = x K^16*tail κ μ := by
    rw [map_sub,map_sub,map_mul,light_position,fix,fix,light_x]
    ring
  rw [he,show slope a b κ = lead a b*κ from rfl,
    show shift a b c u w κ μ = lead a b*μ+linear a b c u w*κ from rfl]
  simp only [map_mul,map_add,map_pow,light_x,fix,tail]
  ring

end J2.LightEight
