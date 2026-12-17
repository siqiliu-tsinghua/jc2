module

public import J2.GD.Jet.Quotient

/-! # The cubic approximation and the first surviving bracket -/

@[expose] public section
noncomputable section
namespace J2.DoubleNine
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q T E W R : Plane K} {f : Polynomial K} {i j : ℕ}

def remainder (P Q T : Plane K) (a b c : K) :=
  C (3:K)*Q - (C (4:K)*(P*T)-T^4) - C a*(x K^3*P) - C b*(x K^6*T^2) - C c*(x K^9*T)

structure Expansion (P Q T E W : Plane K) (f : Polynomial K) : Prop where
  ne : f ≠ 0
  degree : f.natDegree = 3
  zero : f.rootMultiplicity 0 = 1
  root : border T = f
  first : border P = f^3
  second : border Q = f^4
  approx : P-T^3 = x K^5*E
  source : localJac 9 12 P Q = x K^10*W

namespace Expansion
variable (h : Expansion P Q T E W f)
include h

theorem cross : localJac 9 3 P T = x K^5*localJac 4 3 E T := by
  have ha : localJac 3 9 T (T^3) = 0 := by
    have hb := localJac_pow 3 3 T T 3
    rw [show localJac 3 3 T T = 0 by unfold localJac; ring,mul_zero] at hb
    exact hb
  have he : localJac 3 9 T (P-T^3) = x K^5*localJac 3 4 T E := by
    rw [h.approx]
    exact localJac_pad (by decide : (4:ℤ) ≤ 9) 3 T E
  rw [localJac_sub,ha,sub_zero] at he
  unfold localJac at *
  linear_combination -he

theorem bracket (a b c : K) :
    localJac 9 12 P (remainder P Q T a b c) =
      x K^10*(C (3:K)*W-(C (4:K)*E+C b*x K*(2*T)+C c*x K^4)*localJac 4 3 E T) := by
  have hp : localJac 9 9 P P = 0 := by unfold localJac; ring
  have ht : localJac 9 12 P (P*T) = P * localJac 9 3 P T := by
    have hv := localJac_mul 9 9 3 P P T
    rw [hp,zero_mul,zero_add] at hv
    exact hv
  have h₁ : localJac 9 12 P (x K^3*P) = x K^3*localJac 9 9 P P :=
    localJac_pad (by decide : (9:ℤ) ≤ 12) 9 P P
  have h₂ : localJac 9 12 P (x K^6*T^2) = x K^6*localJac 9 6 P (T^2) :=
    localJac_pad (by decide : (6:ℤ) ≤ 12) 9 P _
  have h₃ : localJac 9 12 P (x K^9*T) = x K^9*localJac 9 3 P T :=
    localJac_pad (by decide : (3:ℤ) ≤ 12) 9 P _
  have h₄ : localJac 9 12 P (T^4) = 4*T^3*localJac 9 3 P T := by
    simpa using localJac_pow 9 3 P T 4
  have h₅ : localJac 9 6 P (T^2) = 2*T*localJac 9 3 P T := by
    simpa using localJac_pow 9 3 P T 2
  simp only [remainder,localJac_sub,localJac_C_mul,h.source,ht,h₁,h₂,h₃,h₄,h₅,hp,h.cross]
  rw [map_ofNat,map_ofNat]
  linear_combination -4*x K^5*localJac 4 3 E T*h.approx

theorem high (a b c : K) : x K^10 ∣ localJac 9 12 P (remainder P Q T a b c) :=
  ⟨_,h.bracket a b c⟩

end Expansion

namespace Expansion

variable [CharZero K] (h : Expansion P Q T E W f)
include h

theorem advance {a b c : K} (hi : x K^i ∣ remainder P Q T a b c)
    (hle : i ≤ j) (hj : j ≤ 10) (hn : ∀ k, i ≤ k → k < j → ¬3 ∣ k) :
    x K^j ∣ remainder P Q T a b c := by
  induction j, hle using Nat.le_induction with
  | base => exact hi
  | succ j hle ih =>
    apply GD.bracket_step (z := 0) (h.high a b c) (by decide) h.first
      (pow_ne_zero _ h.ne) (by rw [Polynomial.natDegree_pow,h.degree]; decide)
      (ih (by omega) (fun k h₁ h₂ => hn k h₁ (by omega))) (by omega)
    intro k
    rw [order_pow h.ne,h.zero,mul_one]
    intro he
    change (9:ℤ)*k = (12-j)*3 at he
    exact hn j hle (by omega) ⟨4-k,by omega⟩

theorem remove_one {a b c : K} (hi : x K^i ∣ remainder P Q T a b c)
    (hl : i < 10) (hv : RowRel 9 (12-i) (border P) (border R)) (hr : border R ≠ 0) :
    ∃ u : K, x K^(i+1) ∣ remainder P Q T a b c-C u*(x K^i*R) := by
  obtain ⟨U,hu⟩ := hi
  have he := h.high a b c
  rw [hu] at he ⊢
  have ht := GD.bracket_order he hl
  obtain ⟨u,hv⟩ : ∃ u, border U = Polynomial.C u*border R := by
    by_cases hn : border U = 0
    · exact ⟨0,by simp [hn]⟩
    obtain ⟨u,_,hx⟩ := ht.unique hv (by decide) (by rw [h.first]; exact pow_ne_zero _ h.ne) hn hr
    exact ⟨u,hx⟩
  refine ⟨u,?_⟩
  rw [pow_succ,mul_left_comm (C u),← mul_sub]
  exact mul_dvd_mul_left _ (x_dvd (by rw [map_sub,map_mul,border_C,hv,sub_self]))

theorem reduced : ∃ a b c D, remainder P Q T a b c = x K^10*D := by
  have he : RowRel 9 3 (border P) (border T) := by
    rw [h.first,h.root,RowRel,Polynomial.derivative_pow]
    norm_num [map_ofNat]
    ring
  have hn : border T ≠ 0 := h.root.trans_ne h.ne
  have h₁ : x K^1 ∣ remainder P Q T 0 0 0 := by
    rw [pow_one]
    apply x_dvd
    simp [remainder,h.second,h.first,h.root,map_ofNat]
    ring
  have h₃ := h.advance h₁ (by decide : 1 ≤ 3) (by decide) (by omega)
  obtain ⟨a,ha⟩ := h.remove_one (R := P) h₃ (by decide)
    (show RowRel 9 9 (border P) (border P) from rfl)
    (by rw [h.first]; exact pow_ne_zero _ h.ne)
  have h₄ : x K^4 ∣ remainder P Q T a 0 0 := by simpa [remainder] using ha
  have h₆ := h.advance h₄ (by decide : 4 ≤ 6) (by decide) (by omega)
  obtain ⟨b,hb⟩ := h.remove_one (R := T^2) h₆ (by decide)
    (by rw [map_pow]; exact he.pow 2) (by rw [map_pow]; exact pow_ne_zero _ hn)
  have h₇ : x K^7 ∣ remainder P Q T a b 0 := by simpa [remainder] using hb
  have h₉ := h.advance h₇ (by decide : 7 ≤ 9) (by decide) (by omega)
  obtain ⟨c,hc⟩ := h.remove_one h₉ (by decide) he hn
  obtain ⟨D,hD⟩ := hc
  exact ⟨a,b,c,D,by simpa [remainder] using hD⟩

end Expansion

end J2.DoubleNine
