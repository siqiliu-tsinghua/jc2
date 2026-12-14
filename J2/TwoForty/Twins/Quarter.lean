module

public import J2.TwoForty.Twins.Integral
public import J2.TwoForty.Twins.Orbit

/-! # The fourth power of the fitted weight on the quarter-integral split -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.Twins
open MvPolynomial Poles Twin Residue

variable {K : Type*} [Field K] {P Q U V A B H T D G M N : Plane K} {f g F S E : Polynomial K}
    {α β J z δ w ε : K} {a b d e r k : ℕ}
variable [CharZero K] [IsAlgClosed K]

theorem Frame.quarter (h : Frame P Q A B f F α J) (hz : f.rootMultiplicity z = 3)
    (u : Right P Q U V g S β J 23 4 5 13 1) : False := by
  obtain ⟨v,h₁,h₂⟩ := h.compare u (bound_one (K := K)) (i := 36) (by decide)
    (L := 1) (W := 1) (m := 0) (n := 0) (by simp) (by simp)
    (j := 6) (l := 6) rfl rfl (by decide) (by decide) (by decide)
  have hv := h.left.side.occurs hz h₁
  obtain ⟨δ,T,hx⟩ := fix_triple h.left.side hz
  obtain ⟨G,E,q⟩ := interpolate (liftRoot 0 α F z δ) (centerPoly (-1) β S)
  obtain ⟨M,hM,hm⟩ := q.left (by simp)
  have hs := h.left.others hz
  have next {n : ℕ} (hn : 4 ≤ n) (hn' : n ≤ 5) (he : Polynomial.X^n ∣ E) :
      Polynomial.X^(n+1) ∣ E := by
    obtain ⟨p,hp⟩ := he
    obtain ⟨W,hW,hb⟩ := q.right_early (by simp) (by decide : 0 < 23) (by decide : 0 < 4)
      (by omega) hp (β := β) (S := S)
      (by rw [read_center]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
    obtain ⟨w,h₃,h₄⟩ := h.compare u (p := 2) q.bound (i := 36+n) (by omega) hM hW
      (j := 1+n) (l := 6) (by omega) (by omega) (by omega) (by decide) (by omega)
    have he' := congr_six u.side u.cap h₄ h₂ (c := -(p.eval 0)) (by rw [hb,map_one,mul_one])
    rw [hx.linear_zero hs hm h₃ (by omega)] at he'
    exact step hp (neg_eq_zero.mp ((mul_eq_zero.mp he'.symm).resolve_right hv))
  have h₅ := next le_rfl (by decide) q.error
  have h₆ := next (by decide : 4 ≤ 5) le_rfl h₅
  obtain ⟨W,hW,hw⟩ := q.quarter (by simp) h₆
  have ha : read 5 1 0 α F (G^4) = x K^20*M^4 := by rw [map_pow,hM,mul_pow,← pow_mul]
  have hb : read 23 4 (-1) β S (G^4) = x K^92*W^4 := by rw [map_pow,hW,mul_pow,← pow_mul]
  obtain ⟨_,e₁,e₂⟩ := h.compare u (p := 8) (q.bound.pow 4) (i := 59) (by decide) ha hb
    (j := 9) (l := 6) rfl rfl (by decide) (by decide) (by decide)
  have he := hx.zero hs hm e₁ (by decide) (by decide) (by decide)
  exact u.fourth (he ▸ e₂) (by rw [map_pow,hw]; ring)

theorem third {l : ℕ} (h : Branch P Q H z 80 2 3 20 5 5 1 5 4 3)
    (s : PositiveSide P Q U 2 3 80 70 10 20 5 10 1 l 30 9) : False := by
  obtain ⟨_,_,_,_,hu,hf,hp,hz⟩ := input h s
  obtain ⟨_,_,_,_,h⟩ := prepare hu hf hp
  obtain ⟨_,_,_,_,_,u|u|u⟩ := h.away
  · exact h.integral u hz
  · exact h.half hz u
  · exact h.quarter hz u

end J2.TwoForty.Twins
