module

public import J2.Moment.Tilt
public import J2.Moment.Prepare
public import J2.Poles.SevenMoments
public import J2.OneSixtyFive.Corner.Final

/-! # The sevenfold angle with an additional cluster on the parent edge -/

@[expose] public section
noncomputable section
namespace J2.TwoForty
open Polynomial Poles Residue Moment

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q A B : Plane K}
    {f : Polynomial K} {J w : K}

structure InnerSeven (P Q : Plane K) (f : Polynomial K) (J : K) : Prop
    extends Poles.Face 3 5 3 2 9 P Q f J where
  root : f.rootMultiplicity 0 = 7
  simple : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 1
  hp : Bound (dir (-1) 1) P 27
  hq : Bound (dir (-1) 1) Q 45

namespace InnerSeven
open OneSixtyFive.Seven

variable (h : InnerSeven P Q f J)
include h

theorem tie : Tie P Q 3 5 7 2 5 := by
  have hh := h.at_zero h.root (by decide)
  obtain ⟨U,V,path,_,t⟩ := hh.forced (by decide +kernel) (by decide : Nat.Coprime 2 5) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial hh (by decide)
  exact t

omit [CharZero K] [IsAlgClosed K] in
theorem top : (border P).coeff 27 = 1 ∧ (border Q).coeff 45 = 1 := by
  rw [h.first,h.second,← show (f^3).natDegree = 27 by rw [natDegree_pow,h.degree],
    ← show (f^5).natDegree = 45 by rw [natDegree_pow,h.degree]]
  exact ⟨(h.monic.pow _).coeff_natDegree,(h.monic.pow _).coeff_natDegree⟩

theorem quotients :
    ∃ A B : Plane K, QuotientPair P Q A B 20 32 ∧ Trapezoid A 1 5 15 ∧
      Trapezoid B 1 8 24 ∧ ∀ {w : K}, AtIndex P Q 27 300 6 w → entry B 6 5 = w := by
  have ht := h.tie
  obtain ⟨U,u,U',m⟩ := preparation (show (border P).Monic by rw [h.first];exact h.monic.pow _)
    (show (border P).natDegree = 27 by rw [h.first,natDegree_pow,h.degree]) (by decide)
    (by decide : 0 < 300)
  obtain ⟨V,v,V',t⟩ := preparation (show (border Q).Monic by rw [h.second];exact h.monic.pow _)
    (show (border Q).natDegree = 45 by rw [h.second,natDegree_pow,h.degree]) (by decide)
    (by decide : 0 < 300)
  have hP : (border P).rootMultiplicity 0 = 21 := by
    rw [h.first,order_pow h.monic.ne_zero,h.root]
  have hQ : (border Q).rootMultiplicity 0 = 35 := by
    rw [h.second,order_pow h.monic.ne_zero,h.root]
  have h₁ : Bound (inward 2 5) (y K^6*P^2) (-96) :=
    (((bound_y _ _).pow _).mul (ht.first.pow 2)).mono (by decide)
  have h₂ : Bound (inward 2 5) (y K^6*Q) (-82) :=
    (((bound_y _ _).pow _).mul ht.second).mono (by decide)
  have ha : Quiet V (v*(y K^6*P^2)) (45) 6 := by
    apply t.quiet (r := 96) (by decide) hQ (by decide : 0 < 2) (by decide : 0 < 5)
      ht.second h₁ (show PowerSource Q (y K^6*P^2) 15 18 2 from
        ⟨P,9,2,dvd_mul_left _ _,rfl,h.source.swap⟩)
    · intro i hi z hz hl
      rw [h.second,order_pow h.monic.ne_zero,show f.rootMultiplicity z = 1 by
        rw [h.second,order_pow h.monic.ne_zero] at hl
        have := h.simple _ hz
        omega]
      omega
    · intro i hi
      omega
    · decide
  have hb : Quiet U (u*(y K^6*Q)) (27) 9 := by
    apply m.quiet (r := 82) (by decide) hP (by decide : 0 < 2) (by decide : 0 < 5)
      ht.first h₂ (h.source.multiple _)
    · intro i hi z hz hl
      rw [h.first,order_pow h.monic.ne_zero,show f.rootMultiplicity z = 1 by
        rw [h.first,order_pow h.monic.ne_zero] at hl
        have := h.simple _ hz
        omega]
      omega
    · intro i hi
      omega
    · decide
  obtain ⟨A,hAx,hA⟩ := t.clear (by decide) (by decide) ha
  obtain ⟨B,hBx,hB⟩ := m.clear (by decide) (by decide) hb
  have ha' := Moment.bound ht.second h₁ (k := 35) (by rw [wt_inward,idx_left,idx_right]; decide)
    (first_coeff hQ (by rw [h.second]; exact pow_ne_zero _ h.monic.ne_zero)) hAx hA
  have hb' := Moment.bound ht.first h₂ (k := 21) (by rw [wt_inward,idx_left,idx_right]; decide)
    (first_coeff hP (by rw [h.first]; exact pow_ne_zero _ h.monic.ne_zero)) hBx hB
  have hy : Bound (dir (-1) 1) (y K^6) 6 := ((bound_y _ _).pow _).mono (by decide)
  have hx : Trapezoid A 1 5 15 := ⟨hAx,Moment.bound h.hq (hy.mul (h.hp.pow 2))
    (k := 45) (by rw [wt_dir,idx_left,idx_right]; decide) (h.top.2.trans_ne one_ne_zero) hAx hA⟩
  have hz : Trapezoid B 1 8 24 := ⟨hBx,Moment.bound h.hp (hy.mul h.hq)
    (k := 27) (by rw [wt_dir,idx_left,idx_right]; decide) (h.top.1.trans_ne one_ne_zero) hBx hB⟩
  exact ⟨A,B,⟨hx.box,hz.box,ha',hb',hA,hB⟩,hx,hz,
    fun hw => m.compare (k := 5) (by decide) (by decide) hb hB (by decide) hw⟩

theorem angular (a : QuotientPair P Q A B 20 32) :
    ∃ u v : K, ∃ σ : ℕ → K, Actual P Q A B u v σ ∧ Frame σ := by
  obtain ⟨q,hn,hp,hq,ht⟩ := border_terms h.monic h.degree h.clock h.root h.first h.second
  obtain ⟨u,v,σ,hu,hv,hh,hf⟩ := leading_frame hn hp hq h.tie h.equation h.jn a
  refine ⟨u,v,σ,hh,hf,?_⟩
  rw [hh.p.read 0 22 (by decide) (by decide)]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hv)) ht

theorem pole (hw : AtIndex P Q 27 300 6 w) : w ≠ 0 := by
  obtain ⟨A,B,a,_,_,hb⟩ := h.quotients
  obtain ⟨u,v,σ,t,b⟩ := h.angular a
  intro he
  exact b.sixth (by rw [t.b.read 6 5 (by decide) (by decide),hb hw,he,mul_zero])

end InnerSeven

end J2.TwoForty
