module

public import J2.Sixfold.Linear.Fiber

/-! # The equations for the linear leading factor -/

@[expose] public section
noncomputable section
namespace J2.Sixfold.Linear
open Polynomial Twisted Double.Cubic

variable {K : Type*} [Field K] {S T L : Plane K} {m : Polynomial K} {A B D : K}

def j₂ (c d e f : Polynomial K) := -3*eulerOp 4 1 (d^3-3*rem0 c d e f)
def j₁ (d e : Polynomial K) := -3*eulerOp 13 3 (d^2*e)
def j₀ (b c d e f : Polynomial K) :=
  3*((2*f-X*derivative f)*d^2-e*(3*(2*d*e)-X*derivative (2*d*e)) +
    b*(4*rem0 c d e f-X*derivative (rem0 c d e f)))

def delta (b c d e f : Polynomial K) :=
  4*j₂ c d e f*j₀ b c d e f-j₁ d e^2

structure Rows (b c d e f m : Polynomial K) (A : K) : Prop where
  an : A ≠ 0
  gap₂ : rem2 b d e f = 0
  gap₁ : rem1 b c d e f = 0
  top : C A = j₂ c d e f
  next : -2*C A*m = j₁ d e
  degree : (delta b c d e f).natDegree = 5
  mark : At (b.eval 0) (c.eval 0) (d.eval 0) (e.eval 0) (f.eval 0) (m.eval 0)

local notation "b" => slice S 1
local notation "c" => slice S 0
local notation "d" => slice T 2
local notation "e" => slice T 1
local notation "f" => slice T 0
local notation "R" => (T^2-S*L)

theorem constant (h : Base S T L) (h₁ : slice R 1 = 0) :
    slice (reduced 1 S T L) 0 = j₀ b c d e f := by
  rw [Base.row]
  norm_num [slice_bracket,Finset.sum_range_succ,h₁,h.ell0,h.ell1,h.r0,j₀,map_ofNat]

theorem rows [CharZero K] (g : Twisted.Small S T L 3 X m A B D) : Rows b c d e f m A := by
  have h : Base S T L := ⟨g.monic,g.next,g.ht,g.hl,g.hr⟩
  have hr : rhs X m A B D = reduced 1 S T L := by
    have hh (E F : ℤ) (P Q : Plane K) : br X E F P Q = localJac E F P Q := by
      rw [bracket]; simp
    rw [g.equation,hh,hh]
    rfl
  have hb := rhs_bound X m A B D
  rw [hr] at hb
  have h₂ : slice R 2 = 0 := by
    have he := hb.slice_zero (j := 4) (by decide)
    rw [h.fourth] at he
    exact euler_zero ((mul_eq_zero.mp he).resolve_left (by norm_num)) (by decide)
  have h₁ : slice R 1 = 0 := by
    have he := hb.slice_zero (j := 3) (by decide)
    rw [h.third] at he
    exact euler_zero ((mul_eq_zero.mp he).resolve_left (by norm_num)) (by decide)
  have ht : slice (reduced 1 S T L) 2 = j₂ c d e f := h.second 1 h₂ h₁
  have hn : slice (reduced 1 S T L) 1 = j₁ d e := h.first 1 h₂ h₁
  have hd := discr_degree m D g.an g.bn
  dsimp only at hd
  rw [hr,ht,hn,constant h h₁] at hd
  exact ⟨g.an,h.r2.symm.trans h₂,h.r1.symm.trans h₁,by rw [← ht,← hr,rhs₂],
    by rw [← hn,← hr,rhs₁],hd,fiber g h⟩

end J2.Sixfold.Linear
