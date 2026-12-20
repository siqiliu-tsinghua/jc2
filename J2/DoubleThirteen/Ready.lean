module

public import J2.DoubleThirteen.Curve
public import J2.DoubleThirteen.Input

/-! # The shared quadratic centre and the two terminal inequalities -/

@[expose] public section
noncomputable section
namespace J2.DoubleThirteen
open Polynomial Residue
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L F D A W C₀ : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

open IntegralAxis
open Octuple380 (curve openChart)
variable {c : K}

structure Ready (P Q : Plane K) (a b c w J : K) : Prop where
  hn : a ≠ 0
  hw : w ≠ 0
  sep : a^2 ≠ w
  jn : J ≠ 0
  source : localJac 66 99 P Q = MvPolynomial.C J*x K^160
  first : Bound (dir 1 1) P 66
  second : Bound (dir 1 1) Q 99
  gridP : Grid P 1 2 66
  gridQ : Grid Q 1 2 99
  topP : border P = mother a w^2
  topQ : border Q = mother a w^3
  last : Tie (OneForty.near a b c P) (OneForty.near a b c Q) 2 3 13 5 2

theorem ready [CharZero K] [IsAlgClosed K] (h : Input P Q H z) :
    ∃ U V : Plane K, ∃ a b c w J, Ready U V a b c w J := by
  obtain ⟨U,V,J,hf,hu,hv,h₁,h₂⟩ := descend h
  obtain ⟨a,w,ha,hw,hs,hg,ho⟩ := positions h
  obtain ⟨_,_,path,_,tie⟩ := (hf.chart ho (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 5 2) (by decide)
  obtain ⟨b,c,rfl,rfl⟩ := Sixfold.quadratic path tie (by decide)
  have he (S : Plane K) : OneForty.near 0 b c (center a S) = OneForty.near a b c S := by
    simp only [OneForty.near,center,subst_subst,map_add,subst_x,subst_y,subst_C,map_zero]
    congr 2
    ring
  rw [he,he] at tie
  exact ⟨U,V,a,b,c,w,J,ha,hw,hs,hf.jn,hf.equation,hu,hv,h₁,h₂,
    hf.first.trans (by rw [hg]),hf.second.trans (by rw [hg]),tie⟩

def adjusted (a b c : K) (n : ℕ) (P : Plane K) :=
  openChart (a^2)⁻¹ b (-((a^2)⁻¹*(2*a*c))) n P

theorem positive_bound [CharZero K] (ha : a ≠ 0) (hp : Bound (dir 1 1) P n)
    (hg : Grid P 1 2 n) (he : 2*n = m+k)
    (ht : Bound (inward 5 2) (OneForty.near a b c P) (-(m:ℤ))) :
    Bound side (adjusted a b c n P) (2*k) := by
  intro d hd
  have hh := edge ha hp hg he ht d hd
  rw [side,wt_dir]
  rw [wt_dir] at hh
  omega

theorem Ready.jacobian [CharZero K] (h : Ready P Q a b c w J) :
    jac (adjusted a b c 66 P) (adjusted a b c 99 Q) =
      MvPolynomial.C (J/2)*(x K+curve (a^2)⁻¹ b (-((a^2)⁻¹*(2*a*c))) (y K)) := by
  have hh := chart_source (p := 2) (by decide) (E := 66) (D := 99) h.first h.second
    h.gridP h.gridQ h.source (k := 1) (by decide)
  norm_num at hh
  rw [adjusted,adjusted,openChart,openChart,jac_subst,hh,map_mul,subst_C,subst_x]
  simp [jac,curve,x,y]

end J2.DoubleThirteen
