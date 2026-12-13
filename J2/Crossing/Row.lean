module

public import J2.Crossing.Primitive
public import J2.Profile
public import J2.Univariate.Gaps

/-! # Projecting a crossing along Y = 1 -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q H L : Plane K} {r s B M g u v D C₀ : ℕ} {a : ℤ}

theorem mixed_steps (hc : Nat.Coprime u v) (hu : 0 < u) (_hv : 0 < v)
    (h : IsWeightedHomogeneous (mixed u v) H a)
    {i j : ℕ} (hi : (row H).coeff i ≠ 0) (hj : (row H).coeff j ≠ 0) (hle : i ≤ j) :
    ∃ n : ℕ, j = i+u*n := by
  obtain ⟨m,hm,rfl⟩ := profile_hit (i := 0) hi
  obtain ⟨n,hn,rfl⟩ := profile_hit (i := 0) hj
  have he := (wt_eq_of_mem h hm).trans (wt_eq_of_mem h hn).symm
  rw [wt_mixed,wt_mixed] at he
  have hy : m 1 ≤ n 1 := by
    have := mul_le_mul_of_nonneg_left (show (m 0:ℤ) ≤ n 0 by omega)
      (Int.natCast_nonneg v)
    have hh : (m 1:ℤ) ≤ n 1 :=
      le_of_mul_le_mul_left (by omega) (show (0:ℤ) < u by omega)
    omega
  obtain ⟨t,ht,_⟩ := primitive_step hc hu he hle hy
  exact ⟨t,ht⟩

theorem mixed_gaps (hc : Nat.Coprime u v) (hu : 0 < u) (hv : 0 < v)
    (h : IsWeightedHomogeneous (mixed u v) H a) : Gaps u (row H) := by
  intro i j hi hj hlt
  obtain ⟨n,he⟩ := mixed_steps hc hu hv h hi hj hlt.le
  have hn : 0 < n := Nat.pos_of_ne_zero fun hz => by simp [hz] at he; omega
  have := Nat.le_mul_of_pos_right u hn
  omega

theorem row_order_zero (f : Polynomial K) :
    f.rootMultiplicity 0 = f.natTrailingDegree := by
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree,map_zero,add_zero,Polynomial.comp_X]

theorem crossing_start_order (h : Crossing P r M B u v)
    (hr : 0 < r) (huv : v < u) (hh : IsWeightedHomogeneous (mixed u v) H D)
    (hn : H ≠ 0) {c : K} (hc : c ≠ 0)
    (he : face (mixed u v) (r*((u:ℤ)*B-v*M)) P = C c * H^r)
    (hd : (D:ℤ) = (u:ℤ)*B-v*M) :
    (u-v)*(row H).rootMultiplicity 0 ≤ D := by
  rw [row_order_zero]
  have hy : mixed u v 1 ≠ 0 := by rw [mixed_one]; exact h.up.ne'
  have ht := profile_bottom hh (by decide : (0 : Fin 2) ≠ 1) hy hn
  rw [profile_zero] at ht
  obtain ⟨m,hm,h₀⟩ := h.start
  have hwt := (mem_face_iff.mp hm).2
  rw [wt_mixed,← hd] at hwt
  rw [he] at hm
  have hle := ((ht.pow r).C_mul hc).bound _ hm
  rw [wt_neg,wt_axis,mul_neg,neg_le_neg_iff] at hle
  have hr' : (0:ℤ) < r := by omega
  have h₁ := mul_le_mul_of_nonneg_left hle (show (0:ℤ) ≤ (u:ℤ)-v by omega)
  have h₂ := mul_le_mul_of_nonneg_left (show (m 0:ℤ) ≤ m 1 by omega) (Int.natCast_nonneg u)
  have heq : ((u:ℤ)-v)*(row H).natTrailingDegree ≤ D := by
    apply le_of_mul_le_mul_left _ hr'
    linear_combination h₁ + h₂ + hwt
  rw [← Nat.cast_sub huv.le] at heq
  exact_mod_cast heq

variable [CharZero K]

theorem mixed_clock (hu : 0 < u) (hv : v < u) (hd : 0 < D)
    (hh : IsWeightedHomogeneous (mixed u v) H D) (hn : H ≠ 0)
    (hl : IsWeightedHomogeneous (mixed u v) L (mixed u v 0 + mixed u v 1))
    (hj : jac H L = H) : Clock (u-v) D (row H) (row L) (u:K) := by
  have hy : mixed u v 1 ≠ 0 := by rw [mixed_one]; omega
  have h₀ := profile_ne hh (by decide : (0 : Fin 2) ≠ 1) hy hn
  refine ⟨by omega,hd,h₀,Nat.cast_ne_zero.mpr hu.ne',?_⟩
  have he := euler_cross hh hl 0
  rw [hj,flux,ite_eq_left rfl,mixed_zero,mixed_one] at he
  have h₁ := congrArg row he
  simp only [map_sub,map_mul,map_add,map_neg,map_natCast,Int.cast_neg,Int.cast_add,
    Int.cast_natCast,row_y,mul_one,row_deriv_x] at h₁
  rw [map_natCast,Nat.cast_sub hv.le]
  linear_combination -h₁

theorem mixed_deg_gt (hu : 0 < u) (hv : v < u)
    (hm : B < M) (he : (D:ℤ) = (u:ℤ)*B-v*M) : D < (u-v)*M := by
  have h₁ := mul_lt_mul_of_pos_left (show (B:ℤ) < M by omega) (show (0:ℤ) < u by omega)
  have h₂ : (D:ℤ) < ((u:ℤ)-v)*M := by rw [he,sub_mul]; omega
  rw [← Nat.cast_sub hv.le] at h₂
  exact_mod_cast h₂

theorem Crossing.heavy [IsAlgClosed K] (h : Crossing P r M B u v)
    (hr : 0 < r) (huv : v < u) (hd : 0 < D) (heq : (D:ℤ) = (u:ℤ)*B-v*M)
    (hcop : Nat.Coprime u v)
    (hh : IsWeightedHomogeneous (mixed u v) H D) (hn : H ≠ 0) (ha : HasAux (mixed u v) H)
    (ht : Top (axis 0) H M) {c : K} (hc : c ≠ 0)
    (he : face (mixed u v) (r*((u:ℤ)*B-v*M)) P = C c * H^r) :
    ∃ z : K, z ≠ 0 ∧ D < (u-v)*(row H).rootMultiplicity z ∧
      u * (row H).rootMultiplicity z ≤ M ∧ (u-v)*(M%u) < D := by
  have hu : 0 < u := by exact_mod_cast h.up
  have hv : 0 < v := by exact_mod_cast h.vp
  have hy : mixed u v 1 ≠ 0 := by rw [mixed_one]; omega
  have hf := profile_ne hh (by decide : (0 : Fin 2) ≠ 1) hy hn
  have htop := profile_top hh (by decide : (0 : Fin 2) ≠ 1) hy hn
  rw [profile_zero] at htop hf
  have hdeg : (row H).natDegree = M := Nat.cast_injective (htop.unique ht)
  obtain ⟨L,hl,hj⟩ := ha
  have e := mixed_clock hu huv hd hh hn hl hj
  have h₀ := crossing_start_order h hr huv hh hn hc he heq
  have hlt := lt_of_le_of_ne h₀ (e.no_resonance 0)
  obtain ⟨z,hz⟩ := e.heavy (hdeg.symm ▸ mixed_deg_gt hu huv h.above heq)
  have hnz : z ≠ 0 := fun h₁ => hz.not_ge (h₁.symm ▸ h₀)
  refine ⟨z,hnz,hz,hdeg ▸ (mixed_gaps hcop hu hv hh).order_bound hnz,?_⟩
  rw [row_order_zero] at hlt
  have hbot := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hf
  have htop' : (row H).coeff M ≠ 0 := by
    rw [← hdeg,Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hf
  obtain ⟨n,he'⟩ := mixed_steps hcop hu hv hh hbot htop'
    ((Polynomial.natTrailingDegree_le_natDegree _).trans_eq hdeg)
  rw [he',Nat.add_mul_mod_self_left]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mod_le _ _)) hlt

end J2
