module

public import J2.Path.Segment

/-!
# Inheriting the lcm of all denominators along a chain

The vertical translation is quantified at the outset. It does not
change a positive face, and is chosen only when reading the other side.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2
open Opposite

variable {K : Type*} [Field K] {P Q H : Plane K} {z : K}
  {r s g M B u v i j D c k d e n : ℕ} {w : Weight} {a : ℤ}

def denominator (D c : ℕ) := D / D.gcd c

theorem denominator_dvd (hp : 0 < D) (he : D ∣ c*n) : denominator D c ∣ n := by
  have hg := Nat.gcd_pos_of_pos_left c hp
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  obtain ⟨a,ha⟩ := he
  refine ⟨a,Nat.mul_right_cancel hg ?_⟩
  rw [mul_right_comm,mul_right_comm (D/D.gcd c),Nat.div_mul_cancel (Nat.gcd_dvd_left D c),
    Nat.div_mul_cancel (Nat.gcd_dvd_right D c),ha]

def Later (u v : ℕ) (w : Weight) : Prop :=
  (0 < w 1 ∧ After (mixed u v) w) ∨ (0 < w 0 ∧ w 0+w 1 ≤ 0)

theorem Later.beyond (h : Later u v w) : Beyond (mixed u v) w := h.imp And.right id

theorem Later.earlier (h : Later u v w) (hi : 0 < i) (hl : v*i < u*j) :
    Later i j w := by
  rcases h with ⟨hw,he⟩|h
  · refine .inl ⟨hw,⟨?_⟩⟩
    have ht := he.det
    rw [mixed_one,mixed_zero] at ht ⊢
    have hh : (v:ℤ)*i < u*j := by exact_mod_cast hl
    apply lt_of_mul_lt_mul_left _ (Int.natCast_nonneg u)
    linear_combination mul_pos (Nat.cast_pos.mpr hi : 0 < (i:ℤ)) ht +
      mul_lt_mul_of_pos_right hh hw
  exact .inr h

theorem later_mixed (hu : 0 < u) (hl : v*i < u*j) : Later i j (mixed u v) := by
  refine .inl ⟨by rw [mixed_one]; exact Nat.cast_pos.mpr hu,⟨?_⟩⟩
  rw [mixed_one,mixed_zero,mixed_one,mixed_zero]
  have hh : (v:ℤ)*i < u*j := by exact_mod_cast hl
  linear_combination hh

/-- Every order on a later face, after dividing out r, is divisible by d. -/
def Inherited (P : Plane K) (r u v d : ℕ) : Prop :=
  ∀ (z : K) ⦃w : Weight⦄ ⦃a : ℤ⦄, Later u v w → Top w (shift z P) a →
    ∀ ⦃μ : Plane K → ℤ⦄, Scales μ → ∀ ⦃n : ℕ⦄,
      μ (face w a (shift z P)) = ↑(r*n:ℕ) → d ∣ n

theorem Rising.inherit_step [CharZero K] [IsAlgClosed K] (h : Rising P r M B u v)
    (hk : MinBad P Q) (hr : 0 < r) (ha : B < M)
    (he : (D:ℤ) = (u:ℤ)*B-v*M) (hd : 0 < D) :
    Inherited P r u v (denominator D (u-v)) := by
  intro t w a hw ht μ hm n hn
  have hy := (bound_y K ordinary).add ((bound_C ordinary t).mono (by simp [ordinary]))
  obtain ⟨hk',_,_⟩ := hk.affine (shift_keller t) (bound_x K ordinary) hy
  obtain ⟨ht',hx⟩ := shift_face h.top (by rw [mixed_one]; exact h.up) t
  have hh : Rising (shift t P) r M B u v :=
    ⟨h.up,h.vp,ht',by rw [hx]; exact h.height,by rw [hx]; exact h.wide⟩
  have hp : 0 < (u:ℤ)*B-v*M := he ▸ Nat.cast_pos.mpr hd
  have h₁ := hh.transfer hk' hr ha hp
  have hs := slope_lt h.vp ha hp
  have he' : mixed u v 0 + mixed u v 1 = (↑(u-v:ℕ):ℤ) := by
    rw [mixed_zero,mixed_one,Nat.cast_sub (by omega : v ≤ u)]; omega
  have h₂ := h₁.dvd_beyond hk'.keller hw.beyond ht hm
  rw [← he,← Nat.cast_mul,he',hn] at h₂
  exact denominator_dvd hd (cancel_step hr h₂)

theorem Branch.inherit_step [CharZero K] [IsAlgClosed K] (h : Branch P Q H z g r s M B u v D c k) :
    Inherited P r u v (denominator D c) := by
  rw [h.edge.sum]
  exact h.crossing.toRising.inherit_step h.minimal h.degrees.left_pos h.edge.above
    h.edge.cast_weight h.edge.dp

namespace Inherited

theorem join (h : Inherited P r i j d) (hi : 0 < i)
    (hl : v*i < u*j) (h' : Inherited P r u v e) : Inherited P r u v (d.lcm e) := by
  intro a w b hw hb μ hm n hn
  exact Nat.lcm_dvd (h a (hw.earlier hi hl) hb hm hn) (h' a hw hb hm hn)

theorem order (h : Inherited P r i j d) (hw : Later i j w) (ht : Top w P a)
    (he : face w a P = C z*H^r) (hz : z ≠ 0) (hn : H ≠ 0)
    {μ : Plane K → ℤ} (hm : Scales μ) (hμ : μ H = n) : d ∣ n := by
  have hi : shift (0:K) = AlgHom.id K (Plane K) := by
    ext l; fin_cases l <;> simp [shift]
  apply h 0 hw (by rw [hi]; exact ht : Top w (shift 0 P) a) hm
  rw [hi,AlgHom.id_apply,he,hm hn _ hz,hμ,Nat.cast_mul]

end Inherited
end J2
