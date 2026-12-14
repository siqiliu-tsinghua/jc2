module

public import J2.TwoForty.Triple.Corrected

/-! # Removing the homogeneous rows before the order-fifteen source -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q W : Plane K} {f : Polynomial K} {J c d e : K} {i j : ℕ}

namespace Fourfold

variable [CharZero K] (h : Fourfold P Q f J)
include h

omit [CharZero K] in
theorem homogeneous : RowRel 12 16 (border P) (border Q) := by
  have ht := congrArg border h.eqn
  rw [border_localJac,map_mul,map_pow,border_x,zero_pow (by decide : 15 ≠ 0),mul_zero,
    sub_eq_zero] at ht
  rw [RowRel,ht,mul_comm (Polynomial.derivative _)]

omit [CharZero K] in
theorem source (c d e : K) : x K^15 ∣ localJac 12 48 P (corrected P Q 4 c d e) :=
  let ⟨V,hV,_⟩ := h.bracket c d e
  ⟨V,hV⟩

theorem advance (hw : x K^15 ∣ localJac 12 48 P W) (hi : x K^i ∣ W)
    (hle : i ≤ j) (hj : j ≤ 15) (hn : ∀ k : ℕ, i ≤ k → k < j → ¬4 ∣ k) : x K^j ∣ W := by
  induction j, hle using Nat.le_induction with
  | base => exact hi
  | succ j hle ih =>
    apply GD.bracket_step (z := 0) hw (by decide) rfl h.nz (by rw [h.deg];decide)
      (ih (by omega) (fun k h₁ h₂ => hn k h₁ (by omega))) (by omega)
    intro k
    have hh := hn j hle (by omega)
    rw [h.order12]
    intro he
    change (12:ℤ)*k = (48-j)*3 at he
    have hb : j+4*k = 48 := by omega
    exact hh ⟨12-k,by omega⟩

theorem remove_one {l : ℕ} (hw : x K^15 ∣ localJac 12 48 P W) (hi : x K^i ∣ W)
    (hl : i < 15) (he : (48:ℤ)-i = j*12+l*16) :
    ∃ u : K, x K^(i+1) ∣ W-C u*(x K^i*(P^j*Q^l)) := by
  obtain ⟨U,rfl⟩ := hi
  have ht := GD.bracket_order hw hl
  have hv : RowRel 12 (48-i) (border P) (border (P^j*Q^l)) := by
    rw [map_mul,map_pow,map_pow,he]
    exact ((show RowRel 12 12 (border P) (border P) from rfl).pow j).mul (h.homogeneous.pow l)
  have hg : border (P^j*Q^l) ≠ 0 := by
    rw [map_mul,map_pow,map_pow,h.second]
    exact mul_ne_zero (pow_ne_zero _ h.nz) (pow_ne_zero _ (pow_ne_zero _ h.ne))
  obtain ⟨u,hu⟩ : ∃ u, border U = Polynomial.C u*border (P^j*Q^l) := by
    by_cases hn : border U = 0
    · exact ⟨0,by simp [hn]⟩
    obtain ⟨u,_,hu⟩ := ht.unique hv (by decide) h.nz hn hg
    exact ⟨u,hu⟩
  refine ⟨u,?_⟩
  rw [pow_succ,mul_left_comm (C u),← mul_sub]
  exact mul_dvd_mul_left _ (x_dvd (by rw [map_sub,map_mul,border_C,hu,sub_self]))

theorem subtract : ∃ c d e W, corrected P Q 4 c d e = x K^15*W := by
  have h₁ : x K^1 ∣ corrected P Q 4 0 0 0 := by
    rw [pow_one]
    apply x_dvd
    simp [corrected,h.first,h.second,← pow_mul]
  have h₄ := h.advance (h.source 0 0 0) h₁ (by decide : 1 ≤ 4) (by decide) (by omega)
  obtain ⟨c,hc⟩ := h.remove_one (j := 1) (l := 2) (h.source 0 0 0) h₄ (by decide) (by decide)
  have h₅ : x K^5 ∣ corrected P Q 4 c 0 0 := by simpa [corrected] using hc
  have h₈ := h.advance (h.source c 0 0) h₅ (by decide : 5 ≤ 8) (by decide) (by omega)
  obtain ⟨d,hd⟩ := h.remove_one (j := 2) (l := 1) (h.source c 0 0) h₈ (by decide) (by decide)
  have h₉ : x K^9 ∣ corrected P Q 4 c d 0 := by simpa [corrected] using hd
  have h₁₂ := h.advance (h.source c d 0) h₉ (by decide : 9 ≤ 12) (by decide) (by omega)
  obtain ⟨e,he⟩ := h.remove_one (j := 3) (l := 0) (h.source c d 0) h₁₂ (by decide) (by decide)
  have h₁₃ : x K^13 ∣ corrected P Q 4 c d e := by simpa [corrected] using he
  exact ⟨c,d,e,h.advance (h.source c d e) h₁₃ (by decide) (by decide) (by omega)⟩

end Fourfold

end J2.TwoForty.First
