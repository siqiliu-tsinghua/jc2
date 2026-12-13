module

public import J2.Seven.Shape

/-! # The five coefficients of the transposed moment identity -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Seven

variable {K : Type*} [Field K] {S T L W D P Q Z : Plane K} {α J c : K}
  {q : Polynomial K}

def tail (S W : Plane K) (c : K) (q : Polynomial K) :=
  S*W^3 - x K*(C c*y K^4) - x K^2*vertical q

def Moments (S T L W : Plane K) (c : K) (q : Polynomial K) : Prop :=
  x K^8 ∣ 3*err S T L - x K^5*tail S W c q

theorem Shape.moments [CharZero K] (h : Shape S T L W α)
    (he : num S T L^2-4*den S T^3 = 4*(x K^16*(C c*y K^4*den S T)+x K^17*D))
    (hd : border D = lin α^2*q) : Moments S T L W c q := by
  obtain ⟨U,hU⟩ := h.small
  obtain ⟨V,hV⟩ := h.mid
  obtain ⟨B,hB⟩ := x_dvd (show border (D-S^2*vertical q) = 0 by
    rw [map_sub,map_mul,map_pow,border_vertical,h.first,hd,sub_self])
  let A := (T^2+T*S*W+S^2*W^2)*V
  have hA : T^3-S^3*W^3 = x K^3*A := by
    unfold A
    linear_combination (T^2+T*S*W+S^2*W^2)*hV
  apply x_pow_cancel (P := 4*S^2)
  · rw [map_mul,map_ofNat,map_pow,h.first]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
  refine ⟨4*A-36*T*U+9*x K^2*L^2-8*x K^3*C c*y K^4*T-4*B,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 10 (X_ne_zero 0 : x K ≠ 0))
  rw [cubic] at he
  unfold den at he
  unfold tail
  linear_combination -he + 4*x K^15*hA - 36*x K^15*T*hU - 4*x K^17*hB

theorem Frame.moments [CharZero K] (h : Frame P Q α J) :
    ∃ S T L W : Plane K, ∃ (c : K) (q : Polynomial K),
      Shape S T L W α ∧ Moments S T L W c q ∧ clock α q = Polynomial.C J := by
  obtain ⟨P,Q,Z,h',hz⟩ := h.normalize
  obtain ⟨S,T,L,W,hs,hp⟩ := h'.extract hz
  have hq := h'.reconstruct hz hs hp
  obtain ⟨c,D,q,he,hd,hc⟩ := h'.sixteen hz
  refine ⟨S,T,L,W,c,q,hs,hs.moments ?_ hd,hc⟩
  rw [← hp,← hq]
  linear_combination 4*he

theorem coeffX_pad_nat (P : Plane K) {m i : ℕ} (hi : m ≤ i) :
    coeffX (x K^m*P) i = coeffX P (i-m) := by
  nth_rw 1 [← Nat.add_sub_cancel' hi]
  exact coeffX_pad _ _ _

theorem coeffX_three (P : Plane K) (i : ℕ) : coeffX (3*P) i = 3*coeffX P i := by
  simpa using coeffX_nat 3 P i

theorem Moments.lower (h : Moments S T L W c q) {i : ℕ} (hi : i < 5) :
    3*coeffX (err S T L) i = 0 := by
  have he := coeffX_eq h (show i < 8 by omega)
  rw [coeffX_three,coeffX_vanish (dvd_mul_right _ _) hi] at he
  exact he

theorem Moments.upper (h : Moments S T L W c q) {i : ℕ} (hi : i < 3) :
    3*coeffX (err S T L) (5+i) = coeffX (tail S W c q) i := by
  have he := coeffX_eq h (show 5+i < 8 by omega)
  rw [coeffX_three,coeffX_pad] at he
  exact he

theorem tail_zero (S W : Plane K) (c : K) (q : Polynomial K) :
    coeffX (tail S W c q) 0 = border S*border W^3 := by simp [tail]

theorem tail_one (S W : Plane K) (c : K) (q : Polynomial K) :
    coeffX (tail S W c q) 1 = coeffX S 1*border W^3 +
        3*border S*border W^2*coeffX W 1-Polynomial.C c*Polynomial.X^4 := by
  rw [tail,coeffX_sub,coeffX_sub,coeffX_vanish (dvd_mul_right _ _) (by decide : 1 < 2)]
  rw [← pow_one (x K),coeffX_pad_nat _ le_rfl]
  norm_num [show W^3 = W*W*W by ring,coeffX_mul,Finset.sum_range_succ]
  ring

theorem tail_two (S W : Plane K) (c : K) (q : Polynomial K) :
    coeffX (tail S W c q) 2 =
      border W*(coeffX S 2*border W^2 + 3*coeffX S 1*border W*coeffX W 1 +
        3*border S*(border W*coeffX W 2+coeffX W 1^2)) - q := by
  have hz : coeffX (C c*y K^4) 1 = 0 := by
    apply Bound.coeffX_zero (((bound_y K (axis 0)).pow 4).C_mul c) (by decide)
  rw [tail,coeffX_sub,coeffX_sub,coeffX_pad_nat _ le_rfl]
  rw [← pow_one (x K),coeffX_pad_nat _ (by decide : 1 ≤ 2)]
  norm_num [show W^3 = W*W*W by ring,coeffX_mul,Finset.sum_range_succ,hz]
  ring

end J2.Seven
