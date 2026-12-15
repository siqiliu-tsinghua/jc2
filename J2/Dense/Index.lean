module

public import J2.Check.Lanes.Index

/-! # Three polynomial exponents in one carry-free index -/

@[expose] public section
noncomputable section
namespace J2.Dense
open Polynomial Check.Packed

variable {K : Type*} [Field K] {x y z u v : K} {i j d e a b m n p : ℕ}
    {f g : Polynomial ℕ}

def width := 256
def height := 16
def level (i : ℕ) := i/width%height

def point (x y z : K) (i : ℕ) := x^(i%width) * y^(level i) * z^(i/width/height)

theorem digits (hd : i%d ≤ m) (he : j%d ≤ n) (hn : m+n < d) :
    (i+j)%d = i%d+j%d ∧ (i+j)/d = i/d+j/d := by
  have h : i%d+j%d < d := by omega
  refine ⟨(Nat.add_mod _ _ _).trans (Nat.mod_eq_of_lt h),?_⟩
  have hh : i+j = i%d+j%d+d*(i/d+j/d) := by
    rw [mul_add,add_add_add_comm,Nat.mod_add_div,Nat.mod_add_div]
  rw [hh,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt h,zero_add]

theorem carry (hi : i%width ≤ d) (hj : j%width ≤ e)
    (ha : level i ≤ a) (hb : level j ≤ b) (hw : d+e < width) (hh : a+b < height) :
    (i+j)%width ≤ d+e ∧ level (i+j) ≤ a+b ∧ point x y z (i+j) = point x y z i*point x y z j := by
  obtain ⟨h₁,h₂⟩ := digits hi hj hw
  obtain ⟨h₃,h₄⟩ := digits ha hb hh
  simp only [point,level,h₁,h₂,h₃,h₄,pow_add]
  exact ⟨Nat.add_le_add hi hj,Nat.add_le_add ha hb,by ring⟩

inductive Represents (x y z : K) (d a : ℕ) : Polynomial ℕ → K → Prop
  | atom (i n : ℕ) (hi : i%width ≤ d) (ha : level i ≤ a) :
      Represents x y z d a (monomial i n) (n*point x y z i)
  | plus {f g : Polynomial ℕ} {u v : K} :
      Represents x y z d a f u → Represents x y z d a g v → Represents x y z d a (f+g) (u+v)

namespace Represents

theorem mono (h : Represents x y z d a f u) (hd : d ≤ e) (ha : a ≤ b) :
    Represents x y z e b f u := by
  induction h with
  | atom i n hi hj => exact .atom _ _ (hi.trans hd) (hj.trans ha)
  | plus _ _ h₁ h₂ => exact .plus h₁ h₂

theorem left (h : Represents x y z e b g v) (hi : i%width ≤ d) (ha : level i ≤ a)
    (hw : d+e < width) (hh : a+b < height) (m : ℕ) :
    Represents x y z (d+e) (a+b) (monomial i m*g) (m*point x y z i*v) := by
  induction h with
  | atom j n hj hb =>
    obtain ⟨h₁,h₂,h₃⟩ := carry (x := x) (y := y) (z := z) hi hj ha hb hw hh
    rw [monomial_mul_monomial,mul_mul_mul_comm,← h₃,← Nat.cast_mul]
    exact .atom _ _ h₁ h₂
  | plus _ _ h₁ h₂ =>
    rw [mul_add,mul_add]
    exact .plus h₁ h₂

theorem mul (h : Represents x y z d a f u) (hg : Represents x y z e b g v)
    (hw : d+e < width) (hh : a+b < height) :
    Represents x y z (d+e) (a+b) (f*g) (u*v) := by
  induction h with
  | atom i n hi ha => exact hg.left hi ha hw hh n
  | plus _ _ h₁ h₂ =>
    rw [add_mul,add_mul]
    exact .plus h₁ h₂

theorem value (h : Represents x y z d a f u) :
    (f.map (Nat.castRingHom K)).sum (fun i n => n*point x y z i) = u := by
  induction h with
  | atom i n hi ha =>
    rw [map_monomial,sum_monomial_index _ _ (by simp)]
    rfl
  | plus _ _ h₁ h₂ =>
    rw [Polynomial.map_add,sum_add_index _ _ _ (by simp) (by intros; rw [add_mul]),h₁,h₂]

end Represents

end J2.Dense
