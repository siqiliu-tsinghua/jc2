module

public import J2.Moment.LinearWeight
public import J2.Moment.BoxQuotient

/-! # Clearing one potential simple pole of a moment -/

@[expose] public section
noncomputable section
namespace J2.Moment
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q B : Plane K} {J z : K} {u : Polynomial K}
    {m M n N k j e i t d l : ℕ}

def linear (z : K) : Plane K := 1-C z*x K

theorem linear_box (z : K) : Box (linear z) 1 0 := by
  have h (w : Weight) : Bound w (1:Plane K) 0 := by simpa using bound_C w (1:K)
  refine ⟨((h _).mono (by decide)).sub ?_,(h _).sub ?_⟩
  · exact (bound_x K _).C_mul z
  exact (bound_x K _).C_mul z

theorem turn_linear (z : K) : turn 1 0 (linear z) = y K-C z := by
  have ht : 1 = monomial (idx 0 0) (1:K) := by simp [monomial_pair]
  have hs : C z*x K = monomial (idx 1 0) z := by simp [monomial_pair]
  rw [linear,map_sub,ht,hs,turn_monomial,turn_monomial]
  simp [monomial_pair]

variable [CharZero K] [IsAlgClosed K]

theorem Model.quiet_linear (h : Model P B u m t) (hm : 0 < m)
    (hpow : Ratio P Q M N 1) (hs : m ≤ M) (hl : l+2*M < t)
    (hw : ∀ w : K, ∀ r : ℕ, 0 < r → (border P).rootMultiplicity w = r →
      ((M:ℤ)+l-N)*r < M ∨ (w = z ∧ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a*r ≤ b*M ∧
        Bound (inward a b) (center w P) (-((a:ℤ)*r)) ∧
        (b*((M:ℤ)+l-N)-a)*r < b*(M:ℤ))) :
    Quiet B (along u*((y K-C z)*Q)) m (l+1) := by
  intro L T hr i hi
  rw [mul_left_comm L] at hr ⊢
  by_contra hn
  obtain ⟨w,r,U,V,hk,hkm,hz,h₂,hu,hv⟩ := (h.piece hr).pole hm (by omega : i < t) hn
  have h₀ : (M:ℤ)+i-N ≤ (M:ℤ)+l-N := by omega
  rcases hw w r hk hz with h₁|⟨rfl,a,b,ha,hb,he,hg,hh⟩
  · have ht := Ratio.weight h₂ hk hu (by omega) hv
      (((hpow.multiply _).multiply L).centered w) (by omega)
    exact h₁.not_ge (ht.trans (mul_le_mul_of_nonneg_right h₀ (by omega)))
  rw [mul_left_comm L] at h₂
  have hq : center w ((y K-C w)*(L*Q)) = y K*center w (L*Q) := by
    rw [map_mul,map_sub,center,subst_y,subst_C,add_sub_cancel_right]
  rw [hq] at h₂
  have ht := Ratio.linear_weight h₂ hk hu (by omega) hv ((hpow.multiply L).centered w)
    (by omega) ha hb he hg
  exact hh.not_ge (ht.trans (mul_le_mul_of_nonneg_right
    (sub_le_sub (mul_le_mul_of_nonneg_left h₀ (by omega)) le_rfl) (by omega)))

/-- The j-th moment becomes a polynomial of degree at most d after
multiplication by 1-zX, if the only potentially deep pole is at z. -/
theorem Box.linear_moment (hp : Box P m M) (hq : Box Q n N)
    (hs : (slice P M).eval 0 = 1) (hm : 0 < m) (hM : m ≤ M) (hd : m+d = 1+n)
    (hf : M ≤ j+1+N)
    (hj : Ratio (turn m M P) (turn n N Q) M N 1)
    (hw : ∀ w : K, ∀ r : ℕ, 0 < r → (border (turn m M P)).rootMultiplicity w = r →
      (j+1)*r < M ∨ (w = z ∧ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a*r ≤ b*M ∧
        Bound (inward a b) (center w (turn m M P)) (-((a:ℤ)*r)) ∧
        b*(j+1)*r < b*M+a*r)) :
    ∃ W, Mark P (linear z*(y K^j*Q)) M W ∧ W.natDegree ≤ d := by
  let l := j+1+N-M
  have hi : M+l = j+1+N := Nat.add_sub_of_le hf
  have he : (M:ℤ)+l-N = ↑(j+1:ℕ) := by omega
  obtain ⟨B,u,h⟩ := model (turn_bound m M P).right (hp.turn_top hs) (l+2*M+1)
  have hv : Quiet B (along u*((y K-C z)*turn n N Q)) m (l+1) := by
    apply h.quiet_linear hm hj hM (by omega)
    intro w r hr hh
    rw [he]
    rcases hw w r hr hh with ha|⟨hz,a,b,ha,hb,hl,hg,ht⟩
    · left; exact_mod_cast ha
    right
    refine ⟨hz,a,b,ha,hb,hl,hg,?_⟩
    rw [sub_mul,sub_lt_iff_lt_add]
    exact_mod_cast ht
  have ht : Box (linear z*Q) (1+n) N := by simpa using (linear_box z).mul hq
  have hu : turn (1+n) N (linear z*Q) = (y K-C z)*turn n N Q := by
    simpa only [zero_add,turn_linear] using (linear_box z).turn_mul hq
  rw [← hu] at hv
  obtain ⟨Z,hy,hx,hdv⟩ := h.clear hm (by omega : l+1 ≤ _) (turn_bound (1+n) N _).right hv
  have hb : Box Z l d := ⟨hx.mono (by omega),hy.mono (by omega)⟩
  rw [mul_left_comm (linear z)]
  exact ⟨_,hp.mark ht hb hi hd (by omega) hdv,
    (turn_bound l d Z).left.slice_degree (by simp)⟩

omit [CharZero K] [IsAlgClosed K] in
theorem Mark.linear_eval {R : Plane K} {W : Polynomial K}
    (h : Mark P (linear z*Q) M W) (hs : (slice P M).eval 0 = 1)
    (hm : 0 < M) (hr : Piece P Q B R M t) (hb : border B = border P) (hi : i+1 < t) :
    entry R (i+1) (M-1)-z*entry R i (M-1) = W.coeff (i+1) := by
  have ht : Piece P (linear z*Q) B (linear z*R) M t := by
    obtain ⟨V,L,Z,T,hc,hp,hq⟩ := hr.data
    refine ⟨hr.monic,((linear_box z).right.mul hr.low).mono (by omega),
      V,linear z*L,Z,linear z*T,hc,hp,?_⟩
    linear_combination linear z*hq
  obtain ⟨D,S,hS,hd,he⟩ := (h.poly_unit hs).jet hm (show 0 < t by omega)
  have hu := x_dvd_entry (ht.unique hS (hb.trans hd.symm)) hi (M-1)
  rw [entry_sub,sub_eq_zero,he _ hi,linear,sub_mul,one_mul,mul_assoc,entry_sub,entry_scale,
    ← pow_one (x K),entry_pad] at hu
  exact hu

end J2.Moment
