module

public import J2.Seventeen.Physical
public import J2.GD.Orders

/-! # The tail of a seventeenfold column and cancellation in degree seven -/

@[expose] public section
noncomputable section
namespace J2.LongSeventeen
open Polynomial GD Seventeen

variable {K : Type*} [Field K] {P Q R : Plane K} {H f g s : K[X]} {u J : K}
    {m γ d i j k : ℕ}
variable {T U S V L : K[X]}

structure Tail (H T : K[X]) (n : ℕ := 7) : Prop where
  factor : H = X^17*T
  monic : T.Monic
  degree : T.natDegree = n
  unit : T.coeff 0 ≠ 0

theorem tail (h : Marked m P Q H J) : ∃ T, Tail H T (m-17) := by
  obtain ⟨T,he,hn⟩ := order_factor h.monic.ne_zero 0
  rw [h.root,map_zero,sub_zero] at he
  have hm : T.Monic := (monic_X.pow 17).of_mul_monic_left (he ▸ h.monic)
  refine ⟨T,he,hm,?_,by rwa [coeff_zero_eq_eval_zero]⟩
  have hh := h.degree
  rw [he,natDegree_mul (monic_X.pow 17).ne_zero hm.ne_zero,natDegree_X_pow] at hh
  omega

theorem Tail.top (h : Tail H T d) : T.coeff d = 1 := by
  rw [← h.degree,coeff_natDegree,h.monic.leadingCoeff]

theorem Tail.low (h : Tail H T d) : H.coeff 17 = T.coeff 0 := by
  rw [h.factor,show 17 = 0+17 by rfl,coeff_X_pow_mul]

theorem Tail.clock (h : Tail H T d) (e : Clock 2 6 H S 1) :
    34*(T*S)+2*(GD.radial T*S)-6*(T*GD.radial S) = X*T := by
  have ht := e.eqn
  rw [h.factor,derivative_mul,derivative_pow,derivative_X] at ht
  norm_num [map_ofNat] at ht
  apply mul_left_cancel₀ (pow_ne_zero 16 (X_ne_zero (R := K)))
  unfold GD.radial
  linear_combination ht

theorem Tail.order {z : K} (h : Tail H T d) (hz : z ≠ 0) :
    H.rootMultiplicity z = T.rootMultiplicity z := by
  rw [h.factor,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) h.monic.ne_zero),
      rootMultiplicity_eq_zero (p := X^17) (by simp [IsRoot,hz]),zero_add]

variable [CharZero K]

theorem Tail.split (h : Tail H T) (e : Clock 2 6 H S 1)
    (ht : H.natDegree = 24) (h₁ : T.coeff 1 = 0) (h₂ : T.coeff 2 = 0) :
    ∃ U : K[X], U.natDegree ≤ 4 ∧ X*T-C (28*T.coeff 0)*S = X^4*U := by
  have hs : S.natDegree ≤ 8 := by
    by_contra! hgt
    have := e.degree (by omega) (by omega)
    omega
  have hc (n : ℕ) := congrArg (fun F : K[X] => F.coeff n) (h.clock e)
  simp only [coeff_sub,coeff_add,coeff_ofNat_mul] at hc
  have w₀ : S.coeff 0 = 0 := by
    have hw := hc 0
    norm_num [convolution,Finset.sum_range_succ,radial_coeff] at hw
    exact hw.resolve_left h.unit
  have hd : X^4 ∣ X*T-C (28*T.coeff 0)*S := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    rw [coeff_sub,coeff_C_mul]
    cases n with
    | zero => simp [w₀]
    | succ n =>
      have ht := hc (n+1)
      rw [coeff_X_mul] at ht ⊢
      have : n ≤ 2 := by omega
      interval_cases n <;>
        norm_num [convolution,Finset.sum_range_succ,radial_coeff,h₁,h₂,w₀] at ht ⊢
      · linear_combination -ht
      · rw [← mul_eq_zero]; linear_combination ht/22
      rw [← mul_eq_zero]; linear_combination ht/16
  obtain ⟨U,hu⟩ := hd
  refine ⟨U,?_,hu⟩
  by_cases hn : U = 0
  · simp [hn]
  have hb : (X*T-C (28*T.coeff 0)*S).natDegree ≤ 8 := by
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_))
    · rw [natDegree_X,h.degree]
    rw [natDegree_C,zero_add]
    exact hs
  rw [hu,natDegree_mul (pow_ne_zero _ X_ne_zero) hn,natDegree_X_pow] at hb
  omega

/-- A light double root rules out an identically zero remainder. -/
theorem Tail.nonzero (h : Tail H T) (e : Clock 2 6 H S 1)
    (hd : ∃ z : K, z ≠ 0 ∧ H.rootMultiplicity z = 2)
    (hu : X*T-C (28*T.coeff 0)*S = X^4*U) : U ≠ 0 := by
  intro hz
  obtain ⟨z,hn,hz'⟩ := hd
  have he := (e.at_root ((rootMultiplicity_pos e.nz).mp (by omega : 0 < H.rootMultiplicity z))).2
  rw [h.order hn] at hz'
  obtain ⟨ha,hb⟩ := (one_lt_rootMultiplicity_iff_isRoot h.monic.ne_zero).mp
    (show 1 < T.rootMultiplicity z by omega)
  rw [hz,mul_zero] at hu
  have ht := congrArg (eval z) (congrArg derivative hu)
  simp [IsRoot] at ha hb
  simp [derivative_mul,ha,hb,h.unit] at ht
  simp [ht] at he

theorem Tail.dvd [IsAlgClosed K] (h : Tail H T) (e : Clock 2 6 H S 1)
    (hl : ∀ z : K, z ≠ 0 → H.rootMultiplicity z ≤ 2)
    (hu : X*T-C (28*T.coeff 0)*S = X^4*U) (hn : U ≠ 0) :
    T ∣ U^2 := by
  apply dvd_of_orders h.monic.ne_zero
  intro z
  rw [order_pow hn]
  by_cases hz : T.IsRoot z
  · have ha : z ≠ 0 := by
      rintro rfl
      apply h.unit
      rw [coeff_zero_eq_eval_zero]
      exact hz
    have hm := hl z ha
    rw [h.order ha] at hm
    have hv := (e.at_root (show H.IsRoot z by rw [h.factor,IsRoot,eval_mul,hz,mul_zero])).1
    have ht := congrArg (eval z) hu
    simp [IsRoot] at hz hv
    simp [hz,hv,ha] at ht
    have := (rootMultiplicity_pos hn).mpr (show U.IsRoot z from ht)
    omega
  rw [rootMultiplicity_eq_zero hz]
  exact Nat.zero_le _

omit [CharZero K] in
theorem Tail.square [IsAlgClosed K] (h : Tail H T) (hu : U.natDegree ≤ 4)
    (hn : U ≠ 0) (ht : T ∣ U^2) :
    ∃ L V : K[X], L.natDegree = 1 ∧ V.natDegree = 3 ∧ T = L*V^2 ∧ U = L*V := by
  obtain ⟨L,hl⟩ := ht
  have hb : L ≠ 0 := fun hz => pow_ne_zero 2 hn (by rw [hl,hz,mul_zero])
  have he := congrArg natDegree hl
  rw [natDegree_pow,natDegree_mul h.monic.ne_zero hb,h.degree] at he
  have hd : L.natDegree = 1 := by omega
  have hv : L ∣ U := by
    apply dvd_of_orders hb
    intro z
    have h₀ := order_le_degree L z
    have h₁ := congrArg (rootMultiplicity z) hl
    rw [order_pow hn,rootMultiplicity_mul (mul_ne_zero h.monic.ne_zero hb)] at h₁
    omega
  obtain ⟨V,hv⟩ := hv
  have ha : V ≠ 0 := fun hz => hn (by rw [hv,hz,mul_zero])
  have hm := congrArg natDegree hv
  rw [natDegree_mul hb ha] at hm
  refine ⟨L,V,hd,by omega,?_,hv⟩
  apply mul_right_cancel₀ hb
  rw [← hl,hv]
  ring

end J2.LongSeventeen
