module

public import J2.Octuple380.Convolution

/-! # The nine free coefficients in the four factors -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Polynomial IntegralAxis

variable {K : Type*} [Field K] {a b c d u v w k t J : K}
    {A B D H I L V W M N Z U S E R P Q f g T : K[X]} {i j n m : ℕ}

open Good GD Check.Lanes
local notation "δ" => GD.radial

namespace Test
variable {e : Form.Env K}

structure Chart where
  a₁ : Form
  a₂ : Form
  a₃ : Form
  a₄ : Form
  b₁ : Form
  b₂ : Form
  b₃ : Form
  e₁ : Form
  d₁ : Form

namespace Chart

def fits (p : Chart) (e : Form.Env K) (A B E D : K[X]) : Prop :=
  A.coeff 1 = Form.eval e p.a₁ ∧ A.coeff 2 = Form.eval e p.a₂ ∧
  A.coeff 3 = Form.eval e p.a₃ ∧ A.coeff 4 = Form.eval e p.a₄ ∧
  B.coeff 1 = Form.eval e p.b₁ ∧ B.coeff 2 = Form.eval e p.b₂ ∧
  B.coeff 3 = Form.eval e p.b₃ ∧ E.coeff 1 = Form.eval e p.e₁ ∧
  D.coeff 1 = Form.eval e p.d₁

def left (p : Chart) : Row
  | 0 => 1
  | 1 => p.a₁
  | 2 => p.a₂
  | 3 => p.a₃
  | 4 => p.a₄
  | _ => 0

def right (p : Chart) : Row
  | 0 => 1
  | 1 => p.b₁
  | 2 => p.b₂
  | 3 => p.b₃
  | _ => 0

def line (x : Form) : Row
  | 0 => 1
  | 1 => x
  | _ => 0

def raw (p : Chart) :=
  conv (conv (conv p.left p.left) p.right) (seventh (line p.d₁))

def short (p : Chart) : Row :=
  let d := line p.d₁
  let e := line p.e₁
  let ds := conv d d
  difference (conv p.left (conv (conv ds ds) d)) (conv p.right (conv (conv e e) e))

def euler (p : Chart) : Row :=
  let a := p.left
  let b := p.right
  let d := line p.d₁
  let e := line p.e₁
  conv (conv d d) (difference (difference (plus
    (conv (conv (conv (radial a) d) b) e)
    (conv (conv (conv (times 5 a) (radial d)) b) e))
    (conv (conv (conv (radial b) a) d) e))
    (conv (conv (conv (times 3 b) a) d) (radial e)))

theorem line_reads {x : Form} (hd : D.natDegree ≤ 1) (h₀ : D.coeff 0 = 1)
    (h₁ : D.coeff 1 = Form.eval e x) : Reads e (line x) D := by
  intro i
  match i with
  | 0 => rw [line,Form.eval_ofNat,Nat.cast_one,h₀]
  | 1 => exact h₁.symm
  | k+2 => change Form.eval e 0 = _; rw [Form.eval_ofNat,Nat.cast_zero,coeff_eq_zero_of_natDegree_lt (by omega)]

variable {p : Chart}

theorem fits.reads (h : p.fits e A B E D) (s : Feasible A B E D) :
    Reads e p.left A ∧ Reads e p.right B ∧ Reads e (line p.e₁) E ∧ Reads e (line p.d₁) D := by
  rcases h with ⟨h₁,h₂,h₃,h₄,g₁,g₂,g₃,hE,hD⟩
  have := s.df
  have := s.dg
  refine ⟨?_,?_,line_reads (by omega) s.e0 hE,line_reads (by omega) s.d0 hD⟩
  · intro i
    match i with
    | 0 => rw [left,Form.eval_ofNat,Nat.cast_one,s.a0]
    | 1 => exact h₁.symm
    | 2 => exact h₂.symm
    | 3 => exact h₃.symm
    | 4 => exact h₄.symm
    | k+5 => change Form.eval e 0 = _; rw [Form.eval_ofNat,Nat.cast_zero,coeff_eq_zero_of_natDegree_lt (by omega)]
  intro i
  match i with
  | 0 => rw [right,Form.eval_ofNat,Nat.cast_one,s.b0]
  | 1 => exact g₁.symm
  | 2 => exact g₂.symm
  | 3 => exact g₃.symm
  | k+4 => change Form.eval e 0 = _; rw [Form.eval_ofNat,Nat.cast_zero,coeff_eq_zero_of_natDegree_lt (by omega)]

theorem fits.base [CharP K 7] (h : p.fits e A B E D) (s : Feasible A B E D) :
    Reads e p.raw (A^2*B*D^7) := by
  obtain ⟨ha,hb,_,hd⟩ := h.reads s
  rw [sq]
  exact ((ha.conv ha).conv hb).conv hd.seventh

theorem fits.short (h : p.fits e A B E D) (s : Feasible A B E D) :
    Reads e p.short (A*D^5-B*E^3) := by
  obtain ⟨ha,hb,he,hd⟩ := h.reads s
  rw [show D^5=D*D*(D*D)*D by ring,show E^3=E*E*E by ring]
  exact (ha.conv (((hd.conv hd).conv (hd.conv hd)).conv hd)).difference
    (hb.conv ((he.conv he).conv he))

theorem fits.euler (h : p.fits e A B E D) (s : Feasible A B E D) :
    Reads e p.euler (residue A B E D) := by
  obtain ⟨ha,hb,he,hd⟩ := h.reads s
  rw [residue,sq]
  have h₁ := ((ha.radial.conv hd).conv hb).conv he
  have h₂ := (((ha.times 5).conv hd.radial).conv hb).conv he
  have h₃ := ((hb.radial.conv ha).conv hd).conv he
  have h₄ := (((hb.times 3).conv ha).conv hd).conv he.radial
  exact (hd.conv hd).conv (((h₁.plus h₂).difference h₃).difference h₄)

end Chart

end Test

end J2.Octuple380
