module

public import J2.AxisEight.Straight

/-! # The common translation and the second displacement -/

@[expose] public section
noncomputable section
namespace J2.AxisEight
open Polynomial Residue IntegralAxis

variable {K : Type*} [Field K] {P Q U V W Z T : Plane K} {J j k z a u v w c e : K}
    {A B F G H I M N D E R L p q f g h b d r s t : K[X]} {i l m n : ℕ}

def speed (P : Plane K) := derivative (border P)

/-- The quadratic coefficient left after moving by the constant speed k. -/
def offset (P : Plane K) (k : K) := coeffX P 2 - C (k^2/2)*derivative (speed P)

theorem Straight.high (h : Straight P Q J) :
    Rows (coeffX P 3) (coeffX Q 4) (coeffX P 2) (coeffX Q 3)
      (coeffX P 1) (coeffX Q 2) (coeffX P 0) (coeffX Q 1) J 0 0 0 := by
  have hh := h.source
  rw [← vertical_C,mul_comm] at hh
  apply rows h.wp h.wq <;> rw [hh,coeffX_x_vertical] <;> norm_num

theorem Straight.an (h : Straight P Q J) : coeffX P 3 ≠ 0 :=
  ne_zero_of_natDegree_gt (by rw [h.da];decide : 0 < (coeffX P 3).natDegree)

theorem Straight.bn (h : Straight P Q J) : coeffX P 1 ≠ 0 :=
  ne_zero_of_natDegree_gt (by rw [h.db];decide : 0 < (coeffX P 1).natDegree)

theorem Straight.en (h : Straight P Q J) : coeffX P 2 ≠ 0 :=
  ne_zero_of_natDegree_gt (by rw [h.de];decide : 0 < (coeffX P 2).natDegree)

theorem Straight.simple (h : Straight P Q J) (z : K) : (coeffX P 3).rootMultiplicity z ≤ 1 := by
  by_contra! hn
  obtain ⟨ha,hb⟩ := (one_lt_rootMultiplicity_iff_isRoot h.an).mp hn
  have ht := congrArg (eval z) h.high.angle
  unfold IsRoot at ha hb
  simp [br,ha,hb] at ht
  exact h.jne ht.symm

variable [CharZero K]

theorem Straight.ds (h : Straight P Q J) : (speed P).natDegree = 26 := by
  rw [speed,natDegree_derivative,h.dp]

theorem Straight.sn (h : Straight P Q J) : speed P ≠ 0 :=
  ne_zero_of_natDegree_gt (by rw [h.ds];decide : 0 < (speed P).natDegree)

theorem Straight.sqn (h : Straight P Q J) : speed Q ≠ 0 := by
  exact ne_zero_of_natDegree_gt (by rw [speed,natDegree_derivative,h.dq];decide :
    0 < (speed Q).natDegree)

theorem Straight.orders (h : Straight P Q J) (z : K) :
    (coeffX P 1).rootMultiplicity z ≤ (speed P).rootMultiplicity z ∧
    ((coeffX P 1).rootMultiplicity z = (speed P).rootMultiplicity z →
      (speed P).rootMultiplicity z ≤ (coeffX P 2).rootMultiplicity z+1 ∧
      (speed P).rootMultiplicity z ≤ (coeffX P 3).rootMultiplicity z+2) :=
  root_bounds h.wp h.wq h.source h.jne rfl h.ds h.dq h.bn h.en h.an z (h.simple z)

theorem Straight.ratio [IsAlgClosed K] (h : Straight P Q J) :
    ∃ k : K, k ≠ 0 ∧ coeffX P 1 = C k*speed P := by
  obtain ⟨f,hf⟩ := GD.dvd_of_orders h.bn (fun z => (h.orders z).1)
  have hn : f ≠ 0 := right_ne_zero_of_mul (hf ▸ h.sn)
  have ht := h.ds
  rw [hf,natDegree_mul h.bn hn,h.db] at ht
  have hc := eq_C_of_natDegree_eq_zero (show f.natDegree = 0 by omega)
  have hk : f.coeff 0 ≠ 0 := fun e => hn (by rw [hc,e,map_zero])
  refine ⟨_,inv_ne_zero hk,?_⟩
  rw [hc] at hf
  rw [hf,mul_left_comm,← map_mul,inv_mul_cancel₀ hk,map_one,mul_one]

theorem Straight.next (h : Straight P Q J) (hk : coeffX P 1 = C k*speed P) :
    coeffX Q 1 = C k*speed Q ∧ offset P k*speed Q = offset Q k*speed P := by
  have he := h.source
  rw [← vertical_C,mul_comm] at he
  have h₀ : coeffX (jac P Q) 0 = 0 := by rw [he,coeffX_x_vertical,ite_eq_right (by decide)]
  have h₁ : coeffX (jac P Q) 1 = 0 := by rw [he,coeffX_x_vertical,ite_eq_right (by decide)]
  simp only [jac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_dx] at h₀ h₁
  simp only [coeffX_zero,← speed.eq_def,hk] at h₀ h₁
  norm_num at h₀ h₁
  simp only [← speed.eq_def] at h₀ h₁
  have ht : coeffX Q 1 = C k*speed Q := by
    apply mul_left_cancel₀ h.sn
    linear_combination -h₀
  refine ⟨ht,?_⟩
  simp only [ht,derivative_C_mul] at h₁
  apply mul_left_cancel₀ (by norm_num : (2:K[X]) ≠ 0)
  have hc : (2:K[X])*C (k^2/2) = C k^2 := by
    rw [← map_ofNat C,← map_mul,show 2*(k^2/2) = k^2 by ring,map_pow]
  unfold offset
  linear_combination h₁ + (derivative (speed Q)*speed P-derivative (speed P)*speed Q)*hc

theorem Straight.bound (h : Straight P Q J) (hn : k ≠ 0)
    (hk : coeffX P 1 = C k*speed P) (z : K) :
    (speed P).rootMultiplicity z ≤ (coeffX P 2).rootMultiplicity z+1 ∧
    (speed P).rootMultiplicity z ≤ (coeffX P 3).rootMultiplicity z+2 := by
  apply (h.orders z).2
  rw [hk,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hn) h.sn),rootMultiplicity_C,zero_add]

theorem Straight.offset_bound (h : Straight P Q J) (hn : k ≠ 0)
    (hk : coeffX P 1 = C k*speed P) (z : K) :
    (X-C z)^((speed P).rootMultiplicity z-1) ∣ offset P k := by
  apply dvd_sub
  · rw [← le_rootMultiplicity_iff h.en]
    have := (h.bound hn hk z).1
    omega
  exact dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd (pow_rootMultiplicity_dvd _ _)) _

theorem Straight.infinity (h : Straight P Q J) (hk : coeffX P 1 = C k*speed P) :
    (offset P k).natDegree ≤ 25 ∧
    (offset P k).coeff 25 = -4*k^2*(speed P).leadingCoeff := by
  have he : (coeffX P 2).leadingCoeff = 9*k^2*(speed P).leadingCoeff := by
    have ht := h.lc
    rw [hk,leadingCoeff_mul,leadingCoeff_C,← speed.eq_def] at ht
    apply mul_right_cancel₀ (leadingCoeff_ne_zero.mpr h.sn)
    linear_combination ht
  constructor
  · refine (natDegree_sub_le ..).trans (max_le h.de.le (natDegree_mul_le.trans ?_))
    rw [natDegree_C,natDegree_derivative,h.ds]
  rw [offset,coeff_sub,coeff_C_mul,coeff_derivative,show (25:ℕ)+1=26 by decide,
    show (coeffX P 2).coeff 25 = (coeffX P 2).leadingCoeff by rw [← h.de,coeff_natDegree],
    show (speed P).coeff 26 = (speed P).leadingCoeff by rw [← h.ds,coeff_natDegree],he]
  norm_num
  ring

end J2.AxisEight
