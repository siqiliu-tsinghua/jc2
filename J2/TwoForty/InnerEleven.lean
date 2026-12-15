module

public import J2.Poles.NestedSplit
public import J2.Poles.ParentSide
public import J2.TwoForty.InnerSeven
public import J2.Eleven.Column

/-! # Clearing both powers at the elevenfold child -/

@[expose] public section
noncomputable section
namespace J2.TwoForty
open Polynomial Poles Residue Moment

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}
    {A B : Plane K} {f : Polynomial K} {J w : K}

/-- A coefficient in row i can extend up to powers 36+2i and 48+2i.
The same bound includes both the integral and the quadratic cover. -/
structure InnerEleven (P Q : Plane K) (f : Polynomial K) (J : K) : Prop
    extends Poles.Face 3 4 3 2 12 P Q f J where
  root : f.rootMultiplicity 0 = 11
  simple : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 1
  hp : Bound (dir (-2) 1) P 36
  hq : Bound (dir (-2) 1) Q 48

structure TwoPowers (P Q A B : Plane K) : Prop where
  a : Trapezoid A 2 4 17
  b : Trapezoid B 2 7 30
  wa : Bound (inward 1 4) A (-16)
  wb : Bound (inward 1 4) B (-28)
  divA : x K^5 ∣ y K^5*Q-P*A
  divB : x K^8 ∣ y K^6*P^2-Q*B

namespace InnerEleven
open OneSixtyFive.Seven
variable (h : InnerEleven P Q f J)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem column : Eleven.Column P Q f J :=
  ⟨h.monic,h.degree,h.root,h.first,h.second,h.jn,h.equation⟩

omit [CharZero K] [IsAlgClosed K] in
theorem top : (border P).coeff 36 = 1 ∧ (border Q).coeff 48 = 1 := by
  rw [h.first,h.second,← show (f^3).natDegree = 36 by rw [natDegree_pow,h.degree],
    ← show (f^4).natDegree = 48 by rw [natDegree_pow,h.degree]]
  exact ⟨(h.monic.pow _).coeff_natDegree,(h.monic.pow _).coeff_natDegree⟩

theorem pole (hw : AtIndex P Q 36 40 3 w) : w ≠ 0 := by
  obtain ⟨B,R,hb,rfl⟩ := hw
  exact h.column.pole hb (hb.border_of_degree (by decide)
    (show (border P).Monic by rw [h.first]; exact h.monic.pow _)
    (by rw [h.first,natDegree_pow,h.degree]) (one_ne_zero (α := K)) (by simp))

theorem quotients : ∃ A B, TwoPowers P Q A B := by
  have ht := h.column.tie
  obtain ⟨U,u,U',m⟩ := preparation (show (border P).Monic by rw [h.first]; exact h.monic.pow _)
    (show (border P).natDegree = 36 by rw [h.first,natDegree_pow,h.degree]) (by decide)
    (by decide : 0 < 300)
  obtain ⟨V,v,V',t⟩ := preparation (show (border Q).Monic by rw [h.second]; exact h.monic.pow _)
    (show (border Q).natDegree = 48 by rw [h.second,natDegree_pow,h.degree]) (by decide)
    (by decide : 0 < 300)
  have hP : (border P).rootMultiplicity 0 = 33 := by
    rw [h.first,order_pow h.monic.ne_zero,h.root]
  have hQ : (border Q).rootMultiplicity 0 = 44 := by
    rw [h.second,order_pow h.monic.ne_zero,h.root]
  have h₁ : Bound (inward 1 4) (y K^5*Q) (-49) :=
    (((bound_y _ _).pow _).mul ht.second).mono (by decide)
  have h₂ : Bound (inward 1 4) (y K^6*P^2) (-72) :=
    (((bound_y _ _).pow _).mul (ht.first.pow 2)).mono (by decide)
  have ha : Quiet U (u*(y K^5*Q)) 36 5 := by
    apply m.quiet (r := 49) (by decide) hP (by decide : 0 < 1) (by decide : 0 < 4)
      ht.first h₁ (h.source.multiple _)
    · intro i hi z hz hl
      rw [h.first,order_pow h.monic.ne_zero,show f.rootMultiplicity z = 1 by
        rw [h.first,order_pow h.monic.ne_zero] at hl
        have := h.simple _ hz
        omega]
      omega
    · intro i hi; omega
    · decide
  have hb : Quiet V (v*(y K^6*P^2)) 48 8 := by
    apply t.quiet (r := 72) (by decide) hQ (by decide : 0 < 1) (by decide : 0 < 4)
      ht.second h₂ (show PowerSource Q (y K^6*P^2) 12 18 2 from
        ⟨P,9,2,dvd_mul_left _ _,rfl,h.source.swap⟩)
    · intro i hi z hz hl
      rw [h.second,order_pow h.monic.ne_zero,show f.rootMultiplicity z = 1 by
        rw [h.second,order_pow h.monic.ne_zero] at hl
        have := h.simple _ hz
        omega]
      omega
    · intro i hi; omega
    · decide
  obtain ⟨A,hAx,hA⟩ := m.clear (by decide) (by decide) ha
  obtain ⟨B,hBx,hB⟩ := t.clear (by decide) (by decide) hb
  have ha' := Moment.bound ht.first h₁ (k := 33) (by rw [wt_inward,idx_left,idx_right]; decide)
    (first_coeff hP (by rw [h.first]; exact pow_ne_zero _ h.monic.ne_zero)) hAx hA
  have hb' := Moment.bound ht.second h₂ (k := 44) (by rw [wt_inward,idx_left,idx_right]; decide)
    (first_coeff hQ (by rw [h.second]; exact pow_ne_zero _ h.monic.ne_zero)) hBx hB
  have hy (i : ℕ) : Bound (dir (-2) 1) (y K^i) i := ((bound_y _ _).pow _).mono (by simp)
  have hx : Trapezoid A 2 4 17 := ⟨hAx,Moment.bound h.hp ((hy 5).mul h.hq)
    (k := 36) (by rw [wt_dir,idx_left,idx_right]; decide) (h.top.1.trans_ne one_ne_zero) hAx hA⟩
  have hz : Trapezoid B 2 7 30 := ⟨hBx,Moment.bound h.hq ((hy 6).mul (h.hp.pow 2))
    (k := 48) (by rw [wt_dir,idx_left,idx_right]; decide) (h.top.2.trans_ne one_ne_zero) hBx hB⟩
  exact ⟨A,B,hx,hz,ha',hb',hA,hB⟩

theorem moments (hp : Bound (axis 0) P 9) (hq : Bound (axis 0) Q 12)
    (t : TwoPowers P Q A B) :
    entry A 4 2 = 0 ∧ entry A 4 3 = 0 ∧ entry B 7 3 = 0 := by
  have p : Trapezoid P 2 9 36 := ⟨hp,h.hp⟩
  have q : Trapezoid Q 2 12 48 := ⟨hq,h.hq⟩
  let U := Moment.tilt 2 9 36 P
  let V := Moment.tilt 2 12 48 Q
  have hh := p.tilt_eqn q h.equation (j := 1) (by decide)
  change localJac 54 72 U V = MvPolynomial.C (-J)*x K^121*y K^1 at hh
  rw [pow_one] at hh
  have hj : Order U V 54 72 5 := by
    refine ⟨MvPolynomial.C (-J)*y K,?_⟩
    change localJac 54 72 U V = x K^121 * _
    rw [hh]; ring
  have hk : Order V U 72 54 5 := by
    refine ⟨-(MvPolynomial.C (-J)*y K),?_⟩
    change localJac 72 54 V U = x K^121 * _
    unfold localJac at hh ⊢
    linear_combination -hh
  have hA := tilt_mark p q t.a (by decide) rfl rfl t.divA
  have hB := t.divB
  rw [pow_two] at hB
  have hm := tilt_mark q (p.mul p) t.b (by decide) rfl rfl hB
  rw [p.tilt_mul p,← pow_two] at hm
  have hj' : Power U V 54 72 5 := by simpa only [pow_one,mul_one] using hj.power 1
  have h₂ := hA.zero_unit (i := 23) (by decide) (p.top h.top.1) hj' (by decide) (by decide)
  have h₃ := hA.zero_unit (i := 22) (by decide) (p.top h.top.1) hj' (by decide) (by decide)
  have h₄ := hm.zero_unit (i := 41) (by decide) (q.top h.top.2) (hk.power 2) (by decide) (by decide)
  rw [slice_coeff,t.a.read (i := 4) (j := 2) rfl rfl] at h₂
  rw [slice_coeff,t.a.read (i := 4) (j := 3) rfl rfl] at h₃
  rw [slice_coeff,t.b.read (i := 7) (j := 3) rfl rfl] at h₄
  exact ⟨h₂,h₃,h₄⟩

end InnerEleven

end J2.TwoForty
