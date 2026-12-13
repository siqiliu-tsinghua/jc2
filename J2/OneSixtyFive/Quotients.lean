module

public import J2.OneSixtyFive.SevenInput
public import J2.OneSixtyFive.Mixed
public import J2.Moment.Unit
public import J2.Poles.PrincipalBound

/-! # Clearing all finite poles at the sevenfold corner -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.OneSixtyFive.Seven
open Moment Residue

variable {K : Type*} [Field K] {P Q R A B : Plane K} {f : Polynomial K} {J : K}

structure QuotientPair (P Q A B : Plane K) (m n : ℕ) : Prop where
  boxA : Box A 5 m
  boxB : Box B 8 n
  wa : Bound (inward 2 5) A (-26)
  wb : Bound (inward 2 5) B (-40)
  divA : x K^6 ∣ y K^6*P^2-Q*A
  divB : x K^9 ∣ y K^6*Q-P*B

abbrev Quotients (P Q A B : Plane K) := QuotientPair P Q A B 15 24

theorem first_coeff {k : ℕ} (h : f.rootMultiplicity 0 = k) (hn : f ≠ 0) :
    f.coeff k ≠ 0 := by
  rw [← h,Polynomial.rootMultiplicity_eq_natTrailingDegree,map_zero,add_zero,Polynomial.comp_X]
  exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hn

theorem Data.other (h : Data P Q R f J) : Source Q P 15 9 2 := by
  refine ⟨-J,?_⟩
  change localJac 15 9 _ _ = C (-J)*x K^22
  have hh := h.equation
  rw [map_neg]
  unfold localJac at hh ⊢
  linear_combination -hh

variable [CharZero K] [IsAlgClosed K]

theorem quotients_of {n M : ℕ} {W : Polynomial K}
    (h : Poles.Principal 3 5 3 2 M 7 n P Q f W J)
    (hs : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 1) (ht : Tie P Q 3 5 7 2 5) :
    ∃ A B : Plane K, QuotientPair P Q A B (M+6) (2*M+6) ∧ entry B 6 5 = W.coeff 6 := by
  have hm := h.pos
  obtain ⟨U,u,m⟩ := model h.poly.height h.poly.origin 300
  obtain ⟨V,v,t⟩ := model h.secondHeight h.other_top 300
  have hP : (border P).rootMultiplicity 0 = 21 := by
    rw [h.first,order_pow h.monic.ne_zero,h.root]
  have hQ : (border Q).rootMultiplicity 0 = 35 := by
    rw [h.second,order_pow h.monic.ne_zero,h.root]
  have h₁ : Bound (inward 2 5) (y K^6*P^2) (-96) :=
    (((bound_y _ _).pow _).mul (ht.first.pow 2)).mono (by decide)
  have h₂ : Bound (inward 2 5) (y K^6*Q) (-82) :=
    (((bound_y _ _).pow _).mul ht.second).mono (by decide)
  have ha : Quiet V (along v*(y K^6*P^2)) (5*M) 6 := by
    apply t.quiet (r := 96) (by omega) hQ (by decide : 0 < 2) (by decide : 0 < 5)
      ht.second h₁ (show PowerSource Q (y K^6*P^2) 15 18 2 from
        ⟨P,9,2,dvd_mul_left _ _,rfl,h.flip⟩)
    · intro i hi z hz hl
      rw [h.second,order_pow h.monic.ne_zero,show f.rootMultiplicity z = 1 by
        rw [h.second,order_pow h.monic.ne_zero] at hl
        have := hs _ hz
        omega]
      omega
    · intro i hi
      omega
    · decide
  have hb : Quiet U (along u*(y K^6*Q)) (3*M) 9 := by
    apply m.quiet (r := 82) (by omega) hP (by decide : 0 < 2) (by decide : 0 < 5)
      ht.first h₂ (h.source.multiple _)
    · intro i hi z hz hl
      rw [h.first,order_pow h.monic.ne_zero,show f.rootMultiplicity z = 1 by
        rw [h.first,order_pow h.monic.ne_zero] at hl
        have := hs _ hz
        omega]
      omega
    · intro i hi
      omega
    · decide
  obtain ⟨A,hAy,hAx,hA⟩ := t.clear (by omega) (by decide)
    ((bound_y_pow _ _).mul (h.poly.height.pow 2)) ha
  obtain ⟨B,hBy,hBx,hB⟩ := m.clear (by omega) (by decide)
    ((bound_y_pow _ _).mul h.secondHeight) hb
  have ha' := Moment.bound ht.second h₁ (k := 35) (by rw [wt_inward,idx_left,idx_right]; decide)
    (first_coeff hQ (by rw [h.second]; exact pow_ne_zero _ h.monic.ne_zero)) hAx hA
  have hb' := Moment.bound ht.first h₂ (k := 21) (by rw [wt_inward,idx_left,idx_right]; decide)
    (first_coeff hP (by rw [h.first]; exact pow_ne_zero _ h.monic.ne_zero)) hBx hB
  exact ⟨A,B,⟨⟨hAx,hAy.mono (by omega)⟩,⟨hBx,hBy.mono (by omega)⟩,ha',hb',hA,hB⟩,
    m.compare (k := 5) h.poly (by omega) (by decide) hb hB (by decide)⟩

theorem Data.quotients (h : Data P Q R f J) :
    ∃ A B : Plane K, Quotients P Q A B ∧ entry B 6 5 = entry R 6 26 := by
  have hh : Poles.Principal 3 5 3 2 9 7 0 P Q f (slice R 26) J :=
    ⟨h.monic,h.deg,h.root,h.clock,h.first,h.second,h.jn,h.equation,by decide,
      by decide,h.table.poly,by rw [h.table.monic.top]; simp,h.monicQ.bound⟩
  rw [← slice_coeff]
  exact quotients_of hh (fun _ ht => h.small ht) h.seven

theorem Data.constraints (h : Data P Q R f J) (hq : Quotients P Q A B)
    (hp : Bound (axis 0) P 9) (hv : Bound (axis 0) Q 15) :
    entry A 4 4 = 0 ∧
      (entry A 4 3 ≠ 0 → entry A 4 3*entry B 8 1 = entry A 5 1*entry B 7 3) :=
  mixed ⟨hp,h.table.monic.bound⟩ ⟨hv,h.monicQ.bound⟩ (by rw [h.table.monic.top]; simp) (by rw [h.monicQ.top]; simp)
    h.equation hq.boxA hq.boxB hq.wa hq.wb hq.divA hq.divB

end J2.OneSixtyFive.Seven
