module

public import J2.Moment.Three
public import J2.Moment.Free
public import J2.Moment.BoxQuotient

/-! # Four consecutive moments and their translation-invariant quadratic and cubic forms -/

@[expose] public section
noncomputable section
namespace J2.Moment
open Residue Polynomial

variable {K : Type*} [Field K] {P Q Z : Plane K} {m M n N h d e k i : ℕ}
    {a b c f G : Polynomial K}

structure Four (P Q : Plane K) (m : ℕ) (a b c f : Polynomial K) : Prop where
  first : Mark P Q m a
  second : Mark P (y K*Q) m b
  third : Mark P (y K*(y K*Q)) m c
  fourth : Mark P (y K*(y K*(y K*Q))) m f

theorem read_four (hp : Box P m M) (hq : Box Q n N) (hz : Box Z d e) (hm : 0 < m)
    (hi : m+d = 4+n) (hj : M+e = N) (he : x K^(d+1) ∣ Q-P*Z) :
    Four (turn m M P) (turn n N Q) m (slice (turn d e Z) 3)
      (slice (turn d e Z) 2) (slice (turn d e Z) 1) (slice (turn d e Z) 0) := by
  have hl := turn_low he (by omega : m+d+1 = d+1+m) hm (M+e)
  rw [map_sub,hp.turn_mul hz,hi,hj,hq.turn_shift,
    show y K^4 = y K*(y K*(y K*y K)) by ring,mul_assoc,mul_assoc,mul_assoc] at hl
  have hu := (turn_bound m M P).right
  obtain ⟨L,hL,hv,ha⟩ := extract hu hm hl
  obtain ⟨T,hT,ht,hb⟩ := extract hu hm hL
  obtain ⟨W,hW,hw,hc⟩ := extract hu hm hT
  obtain ⟨S,hS,hs,_⟩ := extract hu hm hW
  exact ⟨⟨hu,S,hS,by rw [hs,hc,hb,ha]⟩,⟨hu,W,hW,by rw [hw,hb,ha]⟩,
    ⟨hu,T,hT,by rw [ht,ha]⟩,⟨hu,L,hL,hv⟩⟩

section
variable {A : Type*} [CommRing A]

def hankel (a b c : A) := a*c-b*b
def skew (a b c f : A) := a*a*f-3*a*b*c+2*b*b*b

def secondShift (a b c G : A) := c+G*b+G*(b+G*a)
def thirdShift (a b c f G : A) := secondShift b c f G+G*secondShift a b c G

theorem hankel_shift (a b c G : A) :
    hankel a (b+G*a) (secondShift a b c G) = hankel a b c := by
  unfold hankel secondShift; ring

theorem skew_shift (a b c f G : A) :
    skew a (b+G*a) (secondShift a b c G) (thirdShift a b c f G) = skew a b c f := by
  unfold skew thirdShift secondShift; ring

theorem hankel_scale (a b c t u : A) :
    hankel (t*u^6*a) (t*u^4*b) (t*u^2*c) = t^2*u^8*hankel a b c := by
  unfold hankel; ring

theorem skew_scale (a b c f t u : A) :
    skew (t*u^6*a) (t*u^4*b) (t*u^2*c) (t*f) = t^3*u^12*skew a b c f := by
  unfold skew; ring

end

theorem Four.shift (h : Four P Q m a b c f) (hm : 0 < m) (G : Polynomial K) :
    Four (move G P) (move G Q) m a (b+G*a) (secondShift a b c G) (thirdShift a b c f G) := by
  have ht := h.first.third h.second h.third hm G
  refine ⟨h.first.shift hm G,h.first.next h.second hm G,ht,?_⟩
  have hv := (h.second.third h.third h.fourth hm G).add_mul ht G
  have he : y K*(y K*move G (y K*Q))+along G*(y K*(y K*move G Q)) =
      y K*(y K*(y K*move G Q)) := by simp only [map_mul,move,subst_y,moveY]; ring
  rw [he] at hv
  exact hv

theorem skew_dvd (ha : X^d ∣ a) (hb : X^(d+k) ∣ b)
    (hc : X^(d+k+k) ∣ c) (hf : X^(d+k+k+k) ∣ f) :
    X^(3*(d+k)) ∣ skew a b c f := by
  unfold skew
  apply dvd_add
  · apply dvd_sub
    · rw [show 3*(d+k) = (d+d)+(d+k+k+k) by omega,pow_add,pow_add X d d]
      exact mul_dvd_mul (mul_dvd_mul ha ha) hf
    · rw [show 3*(d+k) = (d+(d+k))+(d+k+k) by omega,pow_add,pow_add X d (d+k)]
      exact mul_dvd_mul (mul_dvd_mul (dvd_mul_of_dvd_right ha _) hb) hc
  rw [show 3*(d+k) = (d+k+(d+k))+(d+k) by omega,pow_add,pow_add X (d+k) (d+k)]
  exact mul_dvd_mul (mul_dvd_mul (dvd_mul_of_dvd_right hb _) hb) hb

theorem Mark.power_companion [CharZero K] {E F : ℕ} {l : ℤ}
    (h : Mark P Q m a) (hm : 0 < m)
    (hp : border P = X^m) (hj : Power P Q E F l) (hc : l ≤ E)
    (h₀ : l ≤ k) (hk : 0 < k) (he : k*m = E)
    (hw : Bound (inward k 1) P (-((k:ℤ)*m))) : Bound (inward k 1) Q (-(F:ℤ)) := by
  obtain ⟨B,R,hR,hB,_⟩ := (h.poly hp).jet hm (N := k*m+1) (by omega)
  have h' := hR.zoom hm (hB.trans hp) hk (by decide : 0 < 1) hw
    (show k*m+1 ≤ 1*(k*m+1) by omega)
  have hh := hj.change hc (show k*m ≤ 1*E by omega) hw
  rw [one_mul,he,tsub_self,one_mul,Nat.cast_one,one_mul] at hh
  apply order_bound
  exact hh.regular (by omega) (h'.degree hm (by decide))

theorem Four.orders [CharZero K] [IsAlgClosed K] {E F : ℕ} {l : ℤ}
    (h : Four P Q m a b c f) (hm : 0 < m) (hp : (slice P m).eval 0 = 1)
    (hj : Power P Q E F l) (hc : l*m ≤ E) (hi : a.coeff i ≠ 0)
    (hh : ((E:ℤ)+i-F)*m = E) (hk : 0 < k) (he : k*m = E) :
    X^i ∣ a ∧ X^(2*(i+k)) ∣ hankel a b c ∧ X^(3*(i+k)) ∣ skew a b c f := by
  obtain ⟨G,hb,h₀⟩ := h.first.locate hm hp hj hc hi hh hk he.le
  have ht := h.shift hm G
  have hk' : l ≤ k := le_of_mul_le_mul_right (hc.trans_eq (by exact_mod_cast he.symm :
    (E:ℤ) = k*(m:ℤ))) (Int.natCast_pos.mpr hm)
  have hl : l ≤ E := hk'.trans (Int.ofNat_le.mpr
    ((Nat.le_mul_of_pos_right k hm).trans_eq he))
  have hq := ht.first.power_companion hm hb (hj.moved G) hl hk' hk he h₀
  have hF : i+k*(m-1) ≤ F := by
    have he' : (E:ℤ)+i-F = k := mul_right_cancel₀ (Int.natCast_pos.mpr hm).ne'
      (hh.trans (by exact_mod_cast he.symm))
    have := (Nat.le_mul_of_pos_right k hm).trans_eq he
    rw [Nat.mul_sub,mul_one,he]; omega
  obtain ⟨ha,h₁⟩ := ht.first.rows ht.second hm hb hk h₀ hq hF
  have h₂ : X^(i+k+k) ∣ secondShift a b c G := by
    apply ht.third.divides hm hb hk h₀ (r := F+k+k) _ (by omega)
    exact ((bound_y _ _).mul ((bound_y _ _).mul hq)).mono (by simp)
  have h₃ : X^(i+k+k+k) ∣ thirdShift a b c f G := by
    apply ht.fourth.divides hm hb hk h₀ (r := F+k+k+k) _ (by omega)
    exact ((bound_y _ _).mul ((bound_y _ _).mul ((bound_y _ _).mul hq))).mono (by simp)
  refine ⟨ha,?_,?_⟩
  · rw [two_mul]
    exact det_dvd ha h₁ h₂
  rw [← skew_shift a b c f G]
  exact skew_dvd ha h₁ h₂ h₃

end J2.Moment
