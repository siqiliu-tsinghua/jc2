module

public import J2.ThreeNinetyOne.Eleven.Visible
public import J2.ThreeNinetyOne.Eleven.Minor

/-! # Separating the first two slots in the second equation -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

variable {K : Type*} [Field K]
    {A B R S : K[X]} {β J δ z a b c d u v : K}
    {f g h r l t p q : Polynomial K} {n i j m k e : ℕ}

variable {s w T M : K[X]} {α γ ρ ξ : K}


def far (h : K[X]) (i : ℕ) := (h^6*GD.radial h).coeff (39+i)
def upper (h : K[X]) (i : ℕ) := (h^7).coeff (39+i)

def lastColumn (h : K[X]) (i : ℕ) :=
  ∑ j ∈ Finset.range (i+1), h.coeff j*(far h (i-j)-j*upper h (i-j))

theorem far_coeff (h : K[X]) (i : ℕ) :
    (39+(i:K))*upper h i = 7*far h i := by
  have he : GD.radial (h^7) = 7*(h^6*GD.radial h) := by
    rw [GD.radial,derivative_pow,GD.radial,Nat.cast_ofNat,map_ofNat]
    ring
  have hh := congrArg (fun p : K[X] => p.coeff (39+i)) he
  rw [GD.radial_coeff,← map_ofNat C 7,coeff_C_mul,Nat.cast_add,Nat.cast_ofNat] at hh
  exact hh

variable [CharZero K]

theorem Visible.upper (hv : Visible h T q w a) (i : ℕ) :
    w.coeff (i+2) = a*7⁻¹*Eleven.upper h i := by
  have hh := hv.rel (i+2)
  rw [hv.tail,Nat.cast_add,Nat.cast_ofNat] at hh
  have he := far_coeff h i
  unfold far at he
  apply mul_left_cancel₀ (show (i:K)+2+37 ≠ 0 by exact_mod_cast (show i+2+37 ≠ 0 by omega))
  linear_combination hh - a*7⁻¹*he

omit [CharZero K] in
theorem Visible.origin (hv : Visible h T q w a) (h₀ : h.coeff 0 = 1) :
    q.coeff 0 = T.coeff 0 ∧
      q.coeff 1 = T.coeff 1-h.coeff 1*(q.coeff 0-w.coeff 0) := by
  have e₀ := hv.eqn.coeff (by decide : 0 < 12)
  have e₁ := hv.eqn.coeff (by decide : 1 < 12)
  simp only [coeff_sub,mul_coeff_zero,mul_coeff_one,h₀,GD.radial_coeff,Nat.cast_zero,
    Nat.cast_one,one_mul,zero_mul,sub_zero] at e₀ e₁
  exact ⟨e₀,by linear_combination e₁⟩

theorem Visible.slots (hv : Visible h T q w a) (hi : i < 10) :
    h.coeff (i+2)*(q.coeff 0-((i:K)+2)*w.coeff 0) +
    h.coeff (i+1)*(q.coeff 1-((i:K)+1)*w.coeff 1) -
    T.coeff (i+2)+a*7⁻¹*lastColumn h i = 0 := by
  let V (j : ℕ) := h.coeff j*q.coeff (i+2-j)-(GD.radial h).coeff j*w.coeff (i+2-j)
  have hh := hv.eqn.coeff (by omega : i+2 < 12)
  rw [coeff_sub,coeff_mul,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => h.coeff j*q.coeff k),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => (GD.radial h).coeff j*w.coeff k),
    ← Finset.sum_sub_distrib] at hh
  change ∑ j ∈ Finset.range (i+2+1), V j = _ at hh
  have hl : ∑ j ∈ Finset.range (i+1), V j = a*7⁻¹*lastColumn h i := by
    rw [lastColumn,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have := Finset.mem_range.mp hj
    unfold V
    rw [show i+2-j = i-j+2 by omega,hv.upper,hv.tail,GD.radial_coeff,far]
    ring
  rw [Finset.sum_range_succ,Finset.sum_range_succ,hl] at hh
  unfold V at hh
  rw [Nat.sub_self,
    show i+2-(i+1) = 1 by omega,GD.radial_coeff,GD.radial_coeff] at hh
  push_cast at hh
  linear_combination hh

end J2.ThreeNinetyOne.Eleven
