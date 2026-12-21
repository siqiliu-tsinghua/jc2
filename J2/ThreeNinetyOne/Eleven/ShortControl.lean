module

public import J2.ThreeNinetyOne.Eleven.ShortObserved

/-! # Bounding the second-response scalar using its fifth entry -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Short

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic
local notation "L" => Good.linear

variable {δ : K} {P Q : Polynomial (ResidueField O)}
open Tangent

variable {x : ℕ → ResidueField O}

variable {ε : K} {W : Polynomial (ResidueField O)} {N : K[X]} {β : K}

namespace Fine

variable [CharZero K] [CharP (ResidueField O) 7]
  (pr : Profile O f g h r t l w v z c e W) (sol : Solid O r c)
include pr sol

theorem outer_rows :
    ∃ y, y 0 = (1:ResidueField O) ∧ ∀ i < 10,
      (7:K)⁻¹*(6*low2 h.coeff 1 v z (2+i)) = c*(6*(37*38)*(7⁻¹*high2 h.coeff i)) ∧
      Red O (6*(37*38)*(7⁻¹*high2 h.coeff i)) (Edge.value y Edge.y₂ i) := by
  obtain ⟨x,hx⟩ := sol.active
  have st := pr.stage
  refine ⟨x,?_,?_⟩
  · have hh := hx.scaled 0 (by decide)
    exact hh.eq (Red.one O) (inv_mul_cancel₀ (by norm_num : (7:K) ≠ 0))
  intro i hi
  have hh := sub_eq_zero.mp (st.source.sys.two i hi)
  rw [div_eq_iff (by norm_num : (37:K)*38 ≠ 0)] at hh
  refine ⟨by rw [hh]; ring,?_⟩
  have h₇ : (7:ResidueField O) = 0 := CharP.cast_eq_zero _ 7
  have hn := (Red.ofNat O 6).mul ((Red.ofNat O 37).mul (Red.ofNat O 38))
  rw [show (6:ResidueField O)*(37*38)=1 by linear_combination 1205*h₇] at hn
  simpa only [one_mul] using hn.mul (st.roots.high hx st.frame st.split st.nz hi)

variable (obs : Observed O v z h d x)
include obs

theorem Observed.control : d*v⁻¹^5*(c*7) ∈ O := by
  obtain ⟨y,hy,hq⟩ := outer_rows pr sol
  obtain ⟨he,hu⟩ := hq 3 (by decide)
  have hn : Edge.value y Edge.y₂ 3 ≠ 0 := by
    change ((5:ℕ):ResidueField O)*y 0 ≠ 0
    rw [hy,mul_one]
    exact char_ne 5 (by decide)
  have hh := (obs.second 3 (by decide)).mul (hu.inv hn)
  have ht := hu.ne hn
  have h₇ : (7:K) ≠ 0 := by norm_num
  convert hh.mem using 1
  rw [← mul_assoc d,show 6*low2 h.coeff 1 v z (2+3) =
    7*(c*(6*(37*38)*(7⁻¹*high2 h.coeff 3))) by rw [← he,← mul_assoc,mul_inv_cancel₀ h₇,one_mul]]
  rw [mul_assoc (d*_) (7*_) (_⁻¹),mul_assoc (7:K) (c*_ ) (_⁻¹),mul_assoc c _ (_⁻¹),mul_inv_cancel₀ ht]
  ring

theorem Observed.low (hi : i < 10) (hj : j < 5) :
    Red O (d*(v⁻¹^j*(6*low2 h.coeff 1 v z (2+i)))) 0 := by
  obtain ⟨y,_,hq⟩ := outer_rows pr sol
  obtain ⟨he,hu⟩ := hq i hi
  obtain ⟨Y,hY⟩ := Red.exists_of_mem (obs.control pr sol)
  have hh := (hY.mul hu).mul (pr.stage.vel.pow (5-j))
  rw [zero_pow (by omega : 5-j ≠ 0),mul_zero] at hh
  have hn := pr.nz
  have h₇ : (7:K) ≠ 0 := by norm_num
  convert hh using 1
  rw [show 6*low2 h.coeff 1 v z (2+i) =
    7*(c*(6*(37*38)*(7⁻¹*high2 h.coeff i))) by rw [← he,← mul_assoc,mul_inv_cancel₀ h₇,one_mul]]
  rw [show v⁻¹^5=v⁻¹^j*v⁻¹^(5-j) by rw [← pow_add,Nat.add_sub_of_le hj.le]]
  simp only [inv_pow]
  field_simp

theorem Observed.differences (hi : 0 < i) (hj : i ≤ 3) : Red O (d*Window.contrast v z h i) 0 := by
  have h₁ : Red O (d*(v⁻¹^i*(6*low2 h.coeff 1 v z i))) 0 := by
    by_cases hk : i = 1
    · rw [hk,show low2 h.coeff 1 v z 1 = 0 by
        norm_num [low2,peel,back,pr.stage.source.sys.one]; ring]
      simpa using Red.zero O
    have hh := obs.low pr sol (by omega : i-2 < 10) (by omega : i < 5)
    rwa [Nat.add_sub_of_le (by omega : 2 ≤ i)] at hh
  have h₂ := obs.low pr sol (by omega : 5+i < 10) (by omega : i < 5)
  rw [Window.contrast,mul_sub,mul_left_comm d (h.coeff 7)]
  simpa [show 2+(5+i) = 7+i by omega] using h₂.sub ((at_seven pr sol).mul h₁)

end Fine

end Short

end J2.ThreeNinetyOne.Eleven
