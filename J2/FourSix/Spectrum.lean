module

public import J2.FourSix.Corrections

/-! # Four corrections and a controlled residue of weight 39 -/

@[expose] public section
noncomputable section
namespace J2.FourSix
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q U V T R : Plane K} {z b J : K} {f g : Polynomial K}
  {m n q : ℕ}

theorem next (he : V = x K^q*T) (ht : border T = 0) : x K^(q+1) ∣ V := by
  rw [he,pow_succ]
  exact mul_dvd_mul_left _ (x_dvd ht)

namespace Frame
variable [CharZero K] (h : Frame P Q f b J)
include h

theorem reduceQ (hq : 0 < q) (hn : 78 = q+n*52) (hd : x K^q ∣ Q^2-P^3) :
    ∃ V, Frame P V f b J ∧ x K^(q+1) ∣ V^2-P^3 := by
  obtain ⟨T,he⟩ := hd
  have hj := h.flux
  rw [he] at hj
  obtain ⟨c,hc⟩ := h.scalar (n := 3+2*n) hj (by omega) (by omega)
  let a := c/2
  have ha : c = 2*a := by unfold a; ring
  let W := C a*P^n
  refine ⟨_,h.adjustQ a hq hn,next (T := T-2*Q*W+x K^q*W^2) ?_ ?_⟩
  · change (Q-x K^q*W)^2-P^3 = _
    linear_combination he
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,border_x,zero_pow hq.ne',
    zero_mul,add_zero,hc,ha,h.face.second,W,border_C,h.face.first]
  rw [pow_add,pow_mul]
  ring

theorem reduceP (hd : x K^52 ∣ Q^2-P^3) :
    ∃ U, Frame U Q f b J ∧ x K^53 ∣ Q^2-U^3 := by
  obtain ⟨T,he⟩ := hd
  have hj := h.flux
  rw [he] at hj
  obtain ⟨c,hc⟩ := h.scalar (n := 4) hj (by decide) (by decide)
  let a := -c/3
  have ha : c = -(3*a) := by unfold a; ring
  refine ⟨_,h.adjustP a,next (q := 52)
    (T := T+3*P^2*C a+x K^52*(x K^52*C a^3-3*P*C a^2)) ?_ ?_⟩
  · linear_combination he
  simp only [map_add,map_mul,map_pow,map_ofNat,map_neg,border_C,border_x,
    zero_pow (by decide : 52 ≠ 0),zero_mul,add_zero,hc,ha,h.face.first]
  ring

theorem reduceLast (hd : x K^104 ∣ Q^2-P^3) :
    ∃ d : K, x K^105 ∣ Q^2-P^3-x K^104*(C d*P) := by
  obtain ⟨T,he⟩ := hd
  have hj := h.flux
  rw [he] at hj
  obtain ⟨d,hd⟩ := h.scalar (n := 2) hj (by decide) (by decide)
  exact ⟨d,next (q := 104) (T := T-C d*P) (by rw [he,mul_sub])
    (by rw [map_sub,hd,map_mul,border_C,h.face.first,sub_self])⟩

variable [IsAlgClosed K]

/-- There are just four slots below 117. The first three changes are
    polynomial changes of the pair, and the fourth retains a multiple of P. -/
theorem normalize : ∃ U V E : Plane K, ∃ d : K, Frame U V f b J ∧
    V^2-U^3 = x K^104*(C d*U)+x K^117*E ∧ Flux U V E 117 J := by
  have h₁ : x K^1 ∣ Q^2-P^3 := by
    rw [pow_one]
    apply x_dvd
    rw [map_sub,map_pow,map_pow,h.face.first,h.face.second,← pow_mul,← pow_mul]
    exact sub_self _
  obtain ⟨V,hv,hd⟩ := h.reduceQ (n := 1) (q := 26) (by decide) rfl
    (h.advance h.flux h₁ (by decide) (by decide) (by intros; omega))
  obtain ⟨U,hu,he⟩ := hv.reduceP
    (hv.advance hv.flux hd (by decide) (by decide) (by intros; omega))
  obtain ⟨W,hw,hf⟩ := hu.reduceQ (n := 0) (q := 78) (by decide) rfl
    (hu.advance hu.flux he (by decide) (by decide) (by intros; omega))
  obtain ⟨d,hg⟩ := hw.reduceLast
    (hw.advance hw.flux hf (by decide) (by decide) (by intros; omega))
  obtain ⟨E,hE⟩ := hw.advance (hw.residual d) hg (n := 117) (by decide) (by decide)
    (by intros; omega)
  have hj := hw.residual d
  rw [hE] at hj
  exact ⟨U,W,E,d,hw,by rw [← hE]; ring,hj.peel (by decide)⟩

end Frame

end J2.FourSix
