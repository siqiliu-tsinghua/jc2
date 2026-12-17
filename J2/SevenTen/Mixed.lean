module

public import J2.SevenTen.Quotients
public import J2.Moment.Paired
public import J2.Moment.Four

/-! # A common translation for the two reversed rational powers -/

@[expose] public section
noncomputable section
namespace J2.SevenTen
open Polynomial Residue Poles Moment

variable {K : Type*} [Field K] {P Q R A B U V Z : Plane K}
    {f g M W : K[X]} {J a b z w : K} {m n k j i γ : ℕ}

open MvPolynomial in
theorem read_padded {M N d e : ℕ} (hp : Box P m M) (hq : Box Q n N) (hz : Box Z d e) (hm : 0 < m)
    (hi : m+d = 2+n) (hj : M+e = k+N) (he : x K^(d+1) ∣ y K^k*Q-P*Z) :
    Mark (Moment.turn m M P) (Moment.turn n N Q) m (slice (Moment.turn d e Z) 1) ∧
    Mark (Moment.turn m M P) (y K*Moment.turn n N Q) m (slice (Moment.turn d e Z) 0) := by
  have hl := turn_low he (by omega : m+d+1 = d+1+m) hm (M+e)
  have hy : Box (y K^k) 2 k :=
    ⟨((bound_y _ _).pow _).mono (by simp [axis]),(bound_y_pow _ _)⟩
  rw [map_sub,hp.turn_mul hz,hi,hj,hy.turn_mul hq,turn_y,pow_two,mul_assoc] at hl
  have hu := (turn_bound m M P).right
  obtain ⟨L,hL,hv,ha⟩ := extract hu hm hl
  obtain ⟨T,hT,ht,_⟩ := extract hu hm hL
  exact ⟨⟨hu,T,hT,by rw [ht,ha]⟩,⟨hu,L,hL,hv⟩⟩

open MvPolynomial in
theorem top_gap {M u v : ℕ} {r : ℤ} (hp : Box P m M)
    (hw : Bound (inward 2 7) P (-r)) (hi : 7*((m:ℤ)-v)+2*((M:ℤ)-u) < r) :
    (slice (Moment.turn m M P) v).coeff u = 0 := by
  rw [slice_coeff]
  by_contra hn
  obtain ⟨t,ht,he⟩ := Moment.turn_hit (mem_support_iff.mpr hn)
  have hh := hw _ ht
  have hx := hp.left _ ht
  have hy := hp.right _ ht
  rw [idx_eq_iff] at he
  rw [wt_inward] at hh
  rw [wt_axis] at hx hy
  omega

variable [CharZero K] [IsAlgClosed K]

/-- Equality of the first allowed indices of both powers determines the
same cubic translation. If the second power is late, both its rows vanish
through the indices in this determinant. -/
theorem determinant {c d : K[X]} (hp : (slice P 15).eval 0 = 1)
    (hp' : (slice (P^4) 60).eval 0 = 1) (hj : Moment.Order P Q 60 84 1)
    (ha : Mark (P^4) (Q^3) 60 f) (hb : Mark (P^4) (y K*Q^3) 60 g)
    (hc : Mark P Q 15 c) (hd : Mark P (y K*Q) 15 d)
    (h₁ : ∀ j, 16 < j → f.coeff j = 0) (h₂ : ∀ j, 28 < j → c.coeff j = 0) :
    f.coeff 15 = 0 ∧ f.coeff 16*d.coeff 31 = g.coeff 19*c.coeff 28 := by
  have hs : Moment.Power P Q 60 84 1 := by simpa using hj.power 1
  refine ⟨ha.zero_ratio (by decide) hp' ((hj.power 3).denominator (by decide : 0 < 4))
    (by decide) (by decide),?_⟩
  by_cases hn : c.coeff 28 = 0
  · have hz : d.coeff 31 = 0 := by
      apply hc.double_order hd (by decide) hp hs.as_ratio (by decide) (by decide)
      intro j _
      rcases lt_trichotomy j 28 with ht|rfl|ht
      · exact hc.zero_unit (by decide) hp hs (by decide) (by norm_num; omega)
      · exact hn
      exact h₂ _ ht
    rw [hz,hn,mul_zero,mul_zero]
  obtain ⟨G,hp₀,hw⟩ := hc.locate (by decide) hp hs (by decide) hn (by decide)
    (by decide : 0 < 4) (by decide)
  have hq := (hc.shift (by decide) G).power_companion (by decide) hp₀ (hs.moved G)
    (by decide) (by decide) (by decide : 0 < 4) rfl hw
  obtain ⟨hc',hd'⟩ := (hc.shift (by decide) G).rows (hc.next hd (by decide) G)
    (by decide) hp₀ (by decide : 0 < 4) hw hq (by decide : 28+4*(15-1) ≤ 84)
  have ha' := ha.shift (by decide) G
  have hb' := ha.next hb (by decide) G
  rw [map_pow,map_pow] at ha' hb'
  obtain ⟨hf,hg⟩ := ha'.rows hb' (by decide) (by rw [map_pow,hp₀,← pow_mul])
    (by decide : 0 < 4) ((hw.pow 4).mono (by decide)) (r := 252)
    ((hq.pow 3).mono (by decide)) (by decide : 16+4*(60-1) ≤ 252)
  have h₃ := Moment.row_coeff hf h₁ hg (by decide : 3 < 4)
  have h₄ := Moment.row_coeff hc' h₂ hd' (by decide : 3 < 4)
  change g.coeff 19+G.coeff 3*f.coeff 16 = 0 at h₃
  change d.coeff 31+G.coeff 3*c.coeff 28 = 0 at h₄
  linear_combination f.coeff 16*h₄-c.coeff 28*h₃

theorem AtTen.mixed (h : AtTen P Q f J) (hs : Rows P Q A B)
    (hp : Box P 15 60) (hq : Box Q 21 84) :
    entry A 4 4 = 0 ∧ entry A 4 3*entry B 8 1 = entry A 5 0*entry B 7 4 := by
  have hj : Moment.Order (Moment.turn 15 60 P) (Moment.turn 21 84 Q) 60 84 1 := by
    exact ⟨MvPolynomial.C (-J)*y K,by
      rw [hp.turn_eqn hq h.equation (j := 1) (by decide),pow_one]; ring⟩
  have ht := read_padded (hp.pow 4) (hq.pow 3) hs.first (by decide) rfl rfl hs.divA
  rw [hp.turn_pow,hq.turn_pow] at ht
  obtain ⟨hc,hd⟩ := read_padded hp hq hs.second (by decide) rfl rfl hs.divB
  have ht₀ : (slice (Moment.turn 15 60 P^4) 60).eval 0 = 1 := by
    rw [← hp.turn_pow]
    exact (hp.pow 4).turn_top h.unit_pow
  have he := determinant (hp.turn_top h.unit) ht₀ hj ht.1 ht.2 hc hd
    (fun j hj => top_gap hs.first (r := 34) hs.wa (by omega))
    (fun j hj => top_gap hs.second (r := 56) hs.wb (by omega))
  simp only [slice_coeff,hs.first.read (show 4+1=5 from rfl) (show 4+15=19 from rfl),
    hs.first.read (show 4+1=5 from rfl) (show 3+16=19 from rfl),
    hs.first.read (show 5+0=5 from rfl) (show 0+19=19 from rfl),
    hs.second.read (show 7+1=8 from rfl) (show 4+28=32 from rfl),
    hs.second.read (show 8+0=8 from rfl) (show 1+31=32 from rfl)] at he
  exact he

theorem Frame.mixed (h : Frame P Q R f J γ) (hs : Rows P Q A B)
    (hγ : 0 < γ) (hu : Bound (axis 0) P 15) :
    entry A 4 4 = 0 ∧ entry A 4 3*entry B 8 1 = entry A 5 0*entry B 7 4 := by
  have hp : Box P 15 60 := ⟨hu,h.table.monic.bound⟩
  have hi := h.origin
  obtain ⟨guide,o⟩ := h.outer_orders (by decide) (by decide) (by decide)
    (z := 0) (by omega) (by omega)
  have hq : Box Q 21 84 := ⟨guide.right (by decide) (by decide) o.vertex
    (by decide) hu hp.right,h.table.second.axis_of_level (by exact_mod_cast hγ)⟩
  exact (h.atTen hγ).mixed hs hp hq

end J2.SevenTen
