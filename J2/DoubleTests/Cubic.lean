module

public import J2.Poles.GroupMoments
public import J2.Poles.DoubleForm
public import J2.Poles.IntegerDouble
public import J2.Poles.DoubleMoments
public import J2.Poles.Angle

/-! # Cubic moments for double roots on integral and ramified faces -/

@[expose] public section
noncomputable section
namespace J2.DoubleTests
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R G : Plane K} {f : Polynomial K} {J z v : K}
    {m n r s D B c γ N i j a b l E F L H : ℕ}

omit [IsAlgClosed K] in
/-- The two types of direct double angle have the same cubic law.
The denominator of the slope is included in the source constant. -/
theorem cubic {A W T : Polynomial K} {u : K}
    (h : EndForm r s 2 b A W u ((b:K)*J)) (hu : u ≠ 0)
    (hs : 1 < s) (hr : s+1 = r*2) (hb : b = s ∨ r = 2 ∧ s = 3 ∧ b = 1)
    (hd : T.degree < ↑(r*2:ℕ)) (he : T.coeff (r*2-1) = v*A.coeff (r*2))
    (hq : A ∣ W-T) :
    (r:K)*s^2*v^3*u^2 = -2*((r:K)-1)^2*((b:K)*J) := by
  rcases hb with rfl|⟨rfl,rfl,rfl⟩
  · exact DoubleForm.law h hs hr hu hd he hq
  have hh := Square.integer_double h hu (by simpa using hd) he hq
  norm_num at hh ⊢
  linear_combination 2*hh

/-- The terminal width scales the common source uniformly at every double root. -/
theorem moments {d : ℕ} (h : Face r s D c B P Q f J) (hr : s+1 = r*2)
    (ht : ∀ t, f.rootMultiplicity t ≤ 2)
    (hc : c ≤ D) (hd : D < c*2) (hB : 0 < B)
    (hs : Sieve.children r s D c 2 (Sieve.survives r s 2) = false)
    (hab : a.Coprime b) (hb : b = s ∨ r = 2 ∧ s = 3 ∧ b = 1)
    (he : b*((r+s)*D-c) = a*((r+s)*2-1)) (hu : b*D = a*2+d) (hd' : 0 < d)
    (hi : b*i+a*(r*2-1) = a*(s*2)) (hn : a*(r*2)+(a*(s*2)+1) ≤ b*N)
    (hl : i+2*(r*D) < N)
    (hw : ((↑(r*D:ℕ):ℤ)+i-↑(s*D:ℕ))*r < ↑(r*D:ℕ))
    (hx : ∀ j < l, Test P Q (r*B) N i j) : PowerMoments f 2 3 l := by
  have h₁ := h.left
  have h₂ := h.right
  have h₀ (t : K) (hz : 0 < f.rootMultiplicity t) (hg : f.rootMultiplicity t ≠ 2)
      (G : Plane K) (v : K)
      (hv : Value (center t P) (center t (G*Q)) (r*f.rootMultiplicity t) N i v) :
      v = 0 := by
    rw [show f.rootMultiplicity t = 1 by have := ht t; omega,mul_one] at hv
    obtain ⟨_,_,hp,hq,hr⟩ := hv
    by_contra hv
    apply hw.not_ge
    apply hp.power_weight (by omega) hq hl (hr.trans_ne hv) ((h.source.multiple G).centered t)
    exact_mod_cast (show c*r ≤ r*D by rw [mul_comm]; exact Nat.mul_le_mul_left _ hc)
  obtain ⟨w,hm,hv⟩ := h.group_moments (k := 2) (by decide) hd hB
    (by omega) hs hab he hi hn hx h₀
  have hr' : (r:K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu' : (r:K)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h₁.ne')
  have hs' : (s:K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb' : (b:K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨-2*((r:K)-1)^2*((b:K)*(J/d))/((r:K)*s^2),w,div_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu')) (mul_ne_zero hb'
      (div_ne_zero h.jn (Nat.cast_ne_zero.mpr hd'.ne'))))
    (mul_ne_zero hr' (pow_ne_zero 2 hs')),hm,fun t hz => ?_⟩
  have ho := (mem_group (by decide : 0 < 2)).mp hz
  obtain ⟨F,hf,hF⟩ := order_factor h.monic.ne_zero t
  rw [ho] at hf
  obtain ⟨A,W,T,hj,hT,ht',hq⟩ := (h.chart ho hd).contribution
    h.first h.second (h.centered t) hs hab he hu hd' hi hn hf (hv t hz)
  rw [mul_div_assoc] at hj
  rw [amplitude_factor hf,eq_div_iff (mul_ne_zero hr' (pow_ne_zero 2 hs'))]
  linear_combination cubic hj hF (by omega) hr hb hT ht' hq

end J2.DoubleTests
