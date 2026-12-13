module

public import J2.GD.Polynomial

/-! # The squarefree factor in (245) and the root count in (247) -/

@[expose] public section
noncomputable section
open Polynomial
open scoped Classical
namespace J2.GD

variable {K : Type*} [Field K] {f J B L Q T W : Polynomial K} {m n : ℕ} {c z : K}

def rad (B : Polynomial K) := ∏ a ∈ B.roots.toFinset, (X-C a)

theorem rad_ne (B : Polynomial K) : rad B ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun a _ => X_sub_C_ne_zero a)

theorem rad_degree (B : Polynomial K) : (rad B).natDegree = B.roots.toFinset.card := by
  rw [rad,natDegree_prod _ _ (fun a _ => X_sub_C_ne_zero a)]
  simp

theorem factor_rad (hb : B ≠ 0) (hz : B.IsRoot z) : X-C z ∣ rad B :=
  Finset.dvd_prod_of_mem _ (Multiset.mem_toFinset.mpr ((mem_roots hb).mpr hz))

theorem rad_dvd (hb : B ≠ 0) (h : ∀ z : K, B.IsRoot z → L.IsRoot z) :
    rad B ∣ L := by
  refine Finset.prod_dvd_of_coprime (fun a _ b _ hne =>
    pairwise_coprime_X_sub_C (s := id) Function.injective_id hne) ?_
  intro a ha
  exact dvd_iff_isRoot.mpr (h a ((mem_roots hb).mp (Multiset.mem_toFinset.mp ha)))

theorem rad_log [IsAlgClosed K] (hb : B ≠ 0) : B ∣ derivative B*rad B := by
  by_cases h₀ : derivative B*rad B = 0
  · rw [h₀]; exact dvd_zero _
  apply dvd_of_orders hb
  intro z
  by_cases hz : B.IsRoot z
  · obtain ⟨g,hg,_⟩ := order_factor hb z
    obtain ⟨t,ht⟩ := factor_rad hb hz
    rw [le_rootMultiplicity_iff h₀,ht,← mul_assoc,mul_comm (derivative B),at_order_derivative hg]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · rw [rootMultiplicity_eq_zero hz]; exact Nat.zero_le _

variable [CharZero K]

theorem rad_solution (hb : B ≠ 0) (e : op n B L = C c*B*J) :
    rad B ∣ L := by
  have hd : B ∣ L*derivative B := by
    refine ⟨C c*J-n*derivative L,?_⟩
    unfold op at e
    linear_combination e
  have hp := log_power hd hb (n := 0) (by simp)
  apply rad_dvd hb
  intro z hz
  have hh := (dvd_iff_isRoot.mpr hz).trans hp
  have h₀ : (L^(0+B.natDegree)).eval z = 0 := dvd_iff_isRoot.mp hh
  rw [eval_pow] at h₀
  exact not_not.mp (fun hn => (pow_ne_zero _ hn) h₀)

theorem count (hc : c ≠ 0) (hb : B ≠ 0) (hj : J ≠ 0)
    (e : op n B L = C c*B*J) : B.roots.toFinset.card ≤ J.natDegree+1 := by
  rw [← rad_degree,← op_degree hc hb hj e]
  exact natDegree_le_of_dvd (rad_solution hb e) (op_ne hc hb hj e)

theorem Parts.count [IsAlgClosed K] {N D : Polynomial K}
    (h : Parts n (f^m) J B) (e : Negative m n f N D c) :
    B.roots.toFinset.card ≤ J.natDegree+1 := by
  obtain ⟨_,hl⟩ := (polynomial_iff h e.pos e.nz e.source).mp ⟨_,_,e⟩
  exact GD.count e.source h.frac_ne h.int_ne hl

/-- T is the polynomial Q B'/B. Its values need no root extension. -/
def operator (n : ℕ) (Q T W : Polynomial K) : Polynomial K :=
  (n:Polynomial K)*(Q*derivative W + derivative Q*W) + T*W

omit [CharZero K] in
theorem operator_eq (n : ℕ) (W : Polynomial K) (ht : derivative B*Q = B*T) :
    op n B (Q*W) = B*operator n Q T W := by
  rw [op,operator,derivative_mul]
  linear_combination W*ht

theorem criterion [IsAlgClosed K] (h : Parts n (f^m) J B)
    (hm : 0 < m) (hf : f ≠ 0) (hc : c ≠ 0) (ht : derivative B*rad B = B*T) :
    (∃ N D : Polynomial K, Negative m n f N D c) ↔
      ∃ W : Polynomial K, operator n (rad B) T W = C c*J := by
  rw [polynomial_iff h hm hf hc]
  constructor
  · rintro ⟨L,he⟩
    obtain ⟨W,rfl⟩ := rad_solution h.frac_ne he
    rw [operator_eq n W ht] at he
    exact ⟨W,mul_left_cancel₀ h.frac_ne (by linear_combination he)⟩
  · rintro ⟨W,he⟩
    exact ⟨rad B*W,by rw [operator_eq n W ht,he]; ring⟩

end J2.GD
