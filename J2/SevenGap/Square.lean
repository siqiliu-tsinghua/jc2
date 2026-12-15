module

public import J2.Moment.Prepare
public import J2.Poles.SevenMoments

/-! # Reading a centered moment directly from the sevenfold angular equations -/

@[expose] public section
noncomputable section
namespace J2.SevenGap
open Polynomial Poles Residue Moment

open OneSixtyFive.Seven

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} {J w : K} {f : Polynomial K} {l : ℕ}

/-- A sevenfold root forces the centered second moment of P²/Q
at order four even when the higher columns have no degree cap. -/
theorem square (h : Poles.Face 3 5 3 2 l P Q f J) (hl : 0 < l)
    (h₀ : f.rootMultiplicity 0 = 7) (hh : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 1)
    (hv : AtIndex Q (y K^2*P^2) (5*l) 300 4 w) : w ≠ 0 := by
  have hx := h.at_zero h₀ (by decide)
  obtain ⟨P',Q',path,_,ht⟩ := hx.forced (by decide +kernel) (by decide : Nat.Coprime 2 5) rfl
  obtain ⟨eP,eQ⟩ := path.trivial hx (by decide)
  subst P' Q'
  obtain ⟨U,u,U',m⟩ := preparation (show (border P).Monic by rw [h.first];exact h.monic.pow _)
    (show (border P).natDegree = (3*l) by rw [h.first,natDegree_pow,h.degree]) (by omega)
    (by decide : 0 < 300)
  obtain ⟨V,v,V',t⟩ := preparation (show (border Q).Monic by rw [h.second];exact h.monic.pow _)
    (show (border Q).natDegree = (5*l) by rw [h.second,natDegree_pow,h.degree]) (by omega)
    (by decide : 0 < 300)
  have hP : (border P).rootMultiplicity 0 = 21 := by
    rw [h.first,order_pow h.monic.ne_zero,h₀]
  have hQ : (border Q).rootMultiplicity 0 = 35 := by
    rw [h.second,order_pow h.monic.ne_zero,h₀]
  have h₁ : Bound (inward 2 5) (y K^6*P^2) (-96) :=
    (((bound_y _ _).pow _).mul (ht.first.pow 2)).mono (by decide)
  have h₂ : Bound (inward 2 5) (y K^6*Q) (-82) :=
    (((bound_y _ _).pow _).mul ht.second).mono (by decide)
  have ha : Quiet V (v*(y K^6*P^2)) ((5*l)) 6 := by
    apply t.quiet (r := 96) (by omega) hQ (by decide : 0 < 2) (by decide : 0 < 5)
      ht.second h₁ (show PowerSource Q (y K^6*P^2) 15 18 2 from
        ⟨P,9,2,dvd_mul_left _ _,rfl,h.source.swap⟩)
    · intro i hi z hz hl
      rw [h.second,order_pow h.monic.ne_zero,show f.rootMultiplicity z = 1 by
        rw [h.second,order_pow h.monic.ne_zero] at hl
        have := hh _ hz
        omega]
      omega
    · intro i hi
      omega
    · decide
  have hb : Quiet U (u*(y K^6*Q)) ((3*l)) 9 := by
    apply m.quiet (r := 82) (by omega) hP (by decide : 0 < 2) (by decide : 0 < 5)
      ht.first h₂ (h.source.multiple _)
    · intro i hi z hz hl
      rw [h.first,order_pow h.monic.ne_zero,show f.rootMultiplicity z = 1 by
        rw [h.first,order_pow h.monic.ne_zero] at hl
        have := hh _ hz
        omega]
      omega
    · intro i hi
      omega
    · decide
  obtain ⟨A,hAx,hA⟩ := t.clear (by omega) (by omega) ha
  obtain ⟨B,hBx,hB⟩ := m.clear (by omega) (by omega) hb
  have ha' := Moment.bound ht.second h₁ (k := 35) (by rw [wt_inward,idx_left,idx_right]; decide)
    (first_coeff hQ (by rw [h.second]; exact pow_ne_zero _ h.monic.ne_zero)) hAx hA
  have hb' := Moment.bound ht.first h₂ (k := 21) (by rw [wt_inward,idx_left,idx_right]; decide)
    (first_coeff hP (by rw [h.first]; exact pow_ne_zero _ h.monic.ne_zero)) hBx hB
  obtain ⟨i,hi⟩ := bound_exists A (axis 1)
  obtain ⟨j,hj⟩ := bound_exists B (axis 1)
  have hw : QuotientPair P Q A B i.toNat j.toNat :=
    ⟨⟨hAx,hi.mono (by omega)⟩,⟨hBx,hj.mono (by omega)⟩,ha',hb',hA,hB⟩
  have he : y K^(3+1)*(y K^2*P^2) = y K^6*P^2 := by rw [← mul_assoc,← pow_add]
  have hr : entry A 4 3 = w :=
    t.compare (l := 6) (by omega) (by decide) (by rw [he]; exact ha) (by rw [he]; exact hA)
      (by decide) hv
  obtain ⟨g,hg,hn⟩ := order_factor h.monic.ne_zero 0
  rw [h₀,map_zero,sub_zero] at hg
  have hp : entry P 0 21 = g.eval 0^3 := by
    rw [entry,← border_coeff,h.first,hg,mul_pow,← pow_mul,coeff_X_pow_mul _ (7*3) 0,
      coeff_zero_eq_eval_zero,eval_pow]
  have hq : entry Q 0 35 = g.eval 0^5 := by
    rw [entry,← border_coeff,h.second,hg,mul_pow,← pow_mul,coeff_X_pow_mul _ (7*5) 0,
      coeff_zero_eq_eval_zero,eval_pow]
  obtain ⟨u,v,σ,_,_,a,r⟩ := leading_frame hn hp hq ht h.equation h.jn hw
  intro hz
  exact r.firstMoment (by rw [a.a.read 4 3 (by decide) (by decide),hr,hz,mul_zero])

end J2.SevenGap
