module

public import J2.ThreeEightyFour.TwelveFactors
import J2.ThreeEightyFour.TwelveInvariant
import J2.GD.Flux.Top

/-! # The degrees six and eight of the two factors -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

variable {A B N D E S T R : K[X]} {P₄ P₃ P₂ P₁ P₀ : Plane K} {p : K[X]}


omit [IsAlgClosed K] in
theorem equation_degree (ht : T.natDegree = 4) (hr : R ≠ 0)
    (h : 3*equation T R = 2*C J) : R.natDegree = 14 := by
  have hv := GD.twoFactor_top 2 7 0 T 1 R
  have he : 3*GD.twoFactor 2 7 0 T 1 R = -(2*C J) := by
    rw [← h]
    norm_num [GD.twoFactor,equation]
    ring
  have hl : (3*(X*GD.twoFactor 2 7 0 T 1 R)).natDegree ≤ 1 := by
    rw [mul_left_comm,he,← map_ofNat (C : K →+* K[X]) 2,← map_mul]
    exact natDegree_mul_le.trans (by rw [natDegree_X,natDegree_neg,natDegree_C])
  have hz := coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt hl (show 1 < T.natDegree+(1 : K[X]).natDegree+R.natDegree by omega))
  have hn : T ≠ 0 := by rintro rfl; simp at ht
  rw [coeff_ofNat_mul,hv,ht] at hz
  norm_num [leadingCoeff_ne_zero.mpr hn,leadingCoeff_ne_zero.mpr hr] at hz
  have hd : (R.natDegree : K) = 14 := by linear_combination hz / 2
  exact_mod_cast hd

omit [IsAlgClosed K] [CharZero K] in
theorem invariant_bound {m k : ℕ} (ht : T.natDegree = 4) (h : (C a*T^m*D).natDegree ≤ k)
    (ha : a ≠ 0) : D.natDegree ≤ k-4*m := by
  by_cases hd : D = 0
  · simp [hd]
  have hn : T ≠ 0 := by rintro rfl; simp at ht
  rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero _ hn)) hd,
    natDegree_mul (C_ne_zero.mpr ha) (pow_ne_zero _ hn),natDegree_C,natDegree_pow,ht] at h
  omega

theorem Attached.bounds (h : Attached P Q) (ht : T.natDegree = 4)
    (he : P = pack (T^6) (2*T^4*B) (T^2*(B^2+2*N)) (D+2*B*N) S) (c : K) :
    D.natDegree ≤ 6 ∧ (lastFactor B D (T^2*(S+C c)-N^2)).natDegree ≤ 8 := by
  obtain ⟨hi,hh⟩ := h.invariants he
  have hd : D.natDegree ≤ 6 := by
    apply invariant_bound (k := 54) (m := 12) (a := 384^3*8) ht _ (by norm_num)
    convert hi using 2
    simp only [map_ofNat,map_mul,map_pow,invI]
    ring
  have hf : (lastFactor B D (T^2*S-N^2)).natDegree ≤ 8 := by
    apply invariant_bound (k := 72) (m := 16) (a := 384^4*32) ht _ (by norm_num)
    convert hh using 2
    simp only [map_ofNat,map_mul,map_pow,invH,lastFactor]
    ring
  refine ⟨hd,?_⟩
  rw [show lastFactor B D (T^2*(S+C c)-N^2) = lastFactor B D (T^2*S-N^2)+T^2*C (2*c)
    by simp [lastFactor,map_ofNat]; ring]
  exact natDegree_add_le _ _ |>.trans (max_le hf
    (natDegree_mul_le.trans (by rw [natDegree_pow,ht,natDegree_C])))

structure Factors (T D R : K[X]) : Prop where
  dr : R.natDegree = 14
  dd : D.natDegree = 6
  first : ∃ c : K, equation T R = C c ∧ c ≠ 0
  factor : D ∣ R
  second : D ∣ ode T D

omit [IsAlgClosed K] in
theorem scale_source (h : 3*equation T R = 2*C J) (hj : J ≠ 0) :
    ∃ c : K, equation T R = C c ∧ c ≠ 0 := by
  refine ⟨2*J/3,?_,div_ne_zero (mul_ne_zero (by norm_num) hj) (by norm_num)⟩
  apply mul_left_cancel₀ (show (3 : K[X]) ≠ 0 by norm_num)
  rw [h,← map_ofNat (C : K →+* K[X]) 2,← map_mul,← map_ofNat (C : K →+* K[X]) 3,
    ← map_mul,mul_div_cancel₀ _ (by norm_num : (3 : K) ≠ 0)]

theorem Column.factors (h : Column P Q f J) (ha : Attached P Q)
    (hc : (group f 3).card = 4) :
    ∃ D R : K[X], Factors (nodes (group f 3)) D R := by
  obtain ⟨_,M,c,hm⟩ := h.four hc
  obtain ⟨B,N,D,S,_,_,v,hp,he⟩ := h.even_pair ha hc
  obtain ⟨hd,hf⟩ := ha.bounds hm.da hp v
  have hr := equation_degree hm.da (equation_ne he.rows.1 h.jn) he.rows.1
  refine ⟨D,_,hr,?_,scale_source he.rows.1 h.jn,dvd_mul_right _ _,he.differential h.jn⟩
  exact le_antisymm hd (by
    have hl := hr.symm.le.trans natDegree_mul_le
    omega)

end J2.ThreeEightyFour.Twelve
