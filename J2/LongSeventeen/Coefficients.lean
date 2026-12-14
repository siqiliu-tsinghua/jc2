module

public import J2.LongSeventeen.Reduction

/-! # Three incompatible coefficient equations for the flat tail -/

@[expose] public section
noncomputable section
namespace J2.LongSeventeen
open Polynomial GD Seventeen

variable {K : Type*} [Field K] {P Q R : Plane K} {H f g s : K[X]} {u J : K}
    {m γ d i j k : ℕ}
variable {T U S V L : K[X]}

/- The three initial constraints after the common low order part is removed. -/
set_option maxHeartbeats 1100000 in
theorem Tail.relations [CharZero K] (h : Tail H T) (e : Clock 2 6 H S 1)
    (h₁ : T.coeff 1 = 0) (h₂ : T.coeff 2 = 0)
    (hu : X*T-C (28*T.coeff 0)*S = X^4*U) :
    8*T.coeff 3 = 5*U.coeff 0 ∧ 3*T.coeff 4 = U.coeff 1 ∧ 4*T.coeff 5 = -U.coeff 2 := by
  let Y := X*T-X^4*U
  have hy : Y = C (28*T.coeff 0)*S := by unfold Y; linear_combination hu
  have ht : 34*(T*Y)+2*(GD.radial T*Y)-6*(T*GD.radial Y) = C (28*T.coeff 0)*(X*T) := by
    rw [hy]
    have hb := h.clock e
    unfold GD.radial at hb ⊢
    rw [derivative_C_mul]
    linear_combination C (28*T.coeff 0)*hb
  have hc (n : ℕ) := congrArg (fun F : K[X] => F.coeff (n+1)) ht
  simp only [coeff_sub,coeff_add,coeff_ofNat_mul,coeff_C_mul,coeff_X_mul] at hc
  have h₃ := hc 3
  have h₄ := hc 4
  have h₅ := hc 5
  norm_num [convolution,Finset.sum_range_succ,radial_coeff,Y,coeff_X,coeff_sub,coeff_X_pow_mul',
    h₁,h₂] at h₃ h₄ h₅
  refine ⟨?_,?_,?_⟩ <;> apply mul_left_cancel₀ h.unit
  · linear_combination h₃/2
  · linear_combination h₄/4
  linear_combination h₅/2

set_option maxHeartbeats 1150000 in
theorem flat_false [CharZero K] (hl : L.natDegree = 1) (hv : V.natDegree = 3)
    (hu : (L*V^2).coeff 0 ≠ 0)
    (h₁ : (L*V^2).coeff 1 = 0) (h₂ : (L*V^2).coeff 2 = 0)
    (h₃ : 8*(L*V^2).coeff 3 = 5*(L*V).coeff 0)
    (h₄ : 3*(L*V^2).coeff 4 = (L*V).coeff 1)
    (h₅ : 4*(L*V^2).coeff 5 = -(L*V).coeff 2) : False := by
  have hL (i : ℕ) (hi : 1 < i) : L.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hV (i : ℕ) (hi : 3 < i) : V.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  norm_num [sq,convolution,Finset.sum_range_succ,
    hL 2 (by decide),hL 3 (by decide),hL 4 (by decide),hL 5 (by decide),
    hV 4 (by decide),hV 5 (by decide)] at hu h₁ h₂ h₃ h₄ h₅
  have hp : L.coeff 0 ≠ 0 := by intro hz; simp [hz] at hu
  have ha : V.coeff 0 ≠ 0 := by intro hz; simp [hz] at hu
  let r := L.coeff 1/L.coeff 0
  have hr : r ≠ 0 := by
    apply div_ne_zero _ hp
    rw [← hl,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro hz; simp [hz] at hl)
  have he : L.coeff 1 = r*L.coeff 0 := (div_mul_cancel₀ _ hp).symm
  rw [he] at h₁ h₂ h₃ h₄ h₅
  have h₀ := mul_ne_zero hp ha
  have hb : V.coeff 1 = -(r*V.coeff 0)/2 := by
    apply mul_left_cancel₀ h₀
    linear_combination h₁/2
  rw [hb] at h₂ h₃ h₄ h₅
  have hc : V.coeff 2 = 3*r^2*V.coeff 0/8 := by
    apply mul_left_cancel₀ h₀
    linear_combination h₂/2
  rw [hc] at h₃ h₄ h₅
  apply mul_ne_zero h₀ (pow_ne_zero 2 hr)
  linear_combination (9*r^2*h₃ - 128*r*h₄ - 240*h₅)/49

theorem Tail.bend [CharZero K] [IsAlgClosed K] (b : Tail H T) (w : Marked 24 P Q H J)
    (hd : ∃ z : K, z ≠ 0 ∧ H.rootMultiplicity z = 2)
    (h₁ : T.coeff 1 = 0) : T.coeff 2 ≠ 0 := by
  intro h₂
  obtain ⟨S,e⟩ := w.clock
  obtain ⟨U,hU,hu⟩ := b.split e w.degree h₁ h₂
  have hn := b.nonzero e hd hu
  obtain ⟨L,V,hl,hv,ht,hw⟩ := b.square hU hn (b.dvd e w.light hu hn)
  obtain ⟨h₃,h₄,h₅⟩ := b.relations e h₁ h₂ hu
  subst T U
  exact flat_false hl hv b.unit h₁ h₂ h₃ h₄ h₅

end J2.LongSeventeen
