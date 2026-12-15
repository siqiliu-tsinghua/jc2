module

public import J2.Good.OrderPower
public import J2.Good.Contract
public import J2.Good.Closed
public import J2.GD.Positive.Theta

/-! # The two surviving degrees after contraction at seventeen -/

@[expose] public section
noncomputable section
namespace J2.FivePairs
open Polynomial Good GD IsLocalRing

variable {K : Type*} [Field K] {A : ValuationSubring K}
  {f g l p q : K[X]} {F G L R : Polynomial (ResidueField A)} {a b c d t u v z r : K}
  {i j k m n : ℕ}

theorem degree_mod (p : ℕ) [CharP K p] (hf : f ≠ 0) (hg : g ≠ 0)
    (ht : theta m n f g = 0) : m*f.natDegree % p = n*g.natDegree % p := by
  have hh := theta_top m n f g
  rw [ht,coeff_zero,eq_comm,← Nat.cast_mul,← Nat.cast_mul,mul_eq_zero,mul_eq_zero] at hh
  exact (CharP.natCast_eq_natCast K p).mp (sub_eq_zero.mp
    ((hh.resolve_right (leadingCoeff_ne_zero.mpr hg)).resolve_right (leadingCoeff_ne_zero.mpr hf)))

scoped instance prime17 : Fact (Nat.Prime 17) := ⟨by decide⟩

variable [CharP K 17]

structure Special (f g l : K[X]) : Prop extends Balance 3 2 17 f g l where
  df : f.natDegree ≤ 5
  dg : g.natDegree ≤ 12
  dl : l.natDegree ≤ 7
  active : f ≠ 1 ∨ g ≠ 1 ∨ l ≠ 1
  contract : l = g^2 → contract 17 (f^2*g^14) = g.map (frobenius K 17)

theorem Special.equations (h : Special f g l) :
    theta 3 2 f g = 0 ∧ theta 2 1 g l = 0 := by
  have hp := CharP.cast_eq_zero (K[X]) 17
  have he := h.first
  have hh := h.second
  rw [hp,zero_mul,eq_comm,mul_eq_zero,bracket_eq] at he
  rw [hp,zero_mul,zero_mul,zero_sub,neg_eq_zero,bracket_eq] at hh
  exact ⟨he.resolve_right (Good.ne_zero h.l0),hh⟩

omit [CharP K 17] in
theorem one_of_zero (hf : f.coeff 0 = 1) (hd : f.natDegree = 0) : f = 1 := by
  rw [eq_C_of_natDegree_eq_zero hd,hf,map_one]

theorem Special.no_square [IsAlgClosed K] (h : Special f g l)
    (hf : f.natDegree = 2) (hg : g.natDegree = 3) : False := by
  have hn := Good.ne_zero h.g0
  have hu := Good.ne_zero h.l0
  have he : l = g^2 := by
    apply orders_eq h.l0 (unit_origin_pow h.g0 _)
    intro z
    have hh := h.equations.2
    rw [theta_eq,mul_eq_zero] at hh
    have hv := Good.orders 17 2 1 hn hu
      (by linear_combination sub_eq_zero.mp (hh.resolve_left X_ne_zero)) z
    have := (order_le_degree g z).trans_eq hg
    have := (order_le_degree l z).trans h.dl
    rw [order_pow hn]
    rw [one_mul] at hv
    omega
  have hd : (f^2*g^14).natDegree ≤ 46 :=
    natDegree_mul_le.trans (by rw [natDegree_pow,natDegree_pow,hf,hg])
  have ht := congrArg (fun F : K[X] => F.coeff 3) (h.contract he)
  simp only [coeff_contract (by decide : 17 ≠ 0),coeff_map] at ht
  have hb := coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 46 < 3*17))
  rw [hb,← hg,coeff_natDegree,eq_comm,← map_zero (frobenius K 17)] at ht
  exact leadingCoeff_ne_zero.mpr hn ((frobenius K 17).injective ht)

theorem Special.degrees [IsAlgClosed K] (h : Special f g l) :
    f.natDegree = 1 ∧ g.natDegree = 10 := by
  have hf := h.df
  have hg := h.dg
  have hl := h.dl
  have h₁ := degree_mod 17 (Good.ne_zero h.f0) (Good.ne_zero h.g0) h.equations.1
  have h₂ := degree_mod 17 (Good.ne_zero h.g0) (Good.ne_zero h.l0) h.equations.2
  have h₃ := h₁.trans h₂
  rw [one_mul,Nat.mod_eq_of_lt (by omega : l.natDegree < 17),Nat.mod_eq_of_lt (by omega : 3*f.natDegree < 17)] at h₃
  have he : f.natDegree ≠ 0 := by
    intro hz
    have hx := one_of_zero h.f0 hz
    have hy := one_of_zero h.g0 (by omega)
    have ht := one_of_zero h.l0 (by omega)
    rcases h.active with hh|hh|hh
    · exact hh hx
    · exact hh hy
    exact hh ht
  have hn : f.natDegree ≠ 2 := fun ht => h.no_square ht (by omega)
  omega

end J2.FivePairs
