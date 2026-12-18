module

public import J2.Orbit360.Read

/-! # All finite rows are consequences of the central profile -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Check

namespace Board
variable {K : Type*} [Field K] {P Q E G U L A : Plane K} {F D : K[X]}
    {J z p e : K} {σ : ℕ → K} {f g : Grid}
    {i j k l m n r s : ℕ}

variable [CharZero K]

set_option maxHeartbeats 600000 in
theorem Reads.start (h : Reads σ E G U L A F D J z p e) (hl : Lead E G J z p e)
    (hf : F.coeff 0 = 1) (k : ℕ) : rowValue σ (origins k) = 0 := by
  unfold origins
  split <;> norm_num [rowValue,value_one,h.base 0 (by decide),h.pv,h.ev,h.zv,
    h.left 0 (by decide),hl.e1,hl.e2,hl.e3,hl.e4,hf]
  · linear_combination hl.simple
  · linear_combination hl.pair
  · ring
  · ring
  · linear_combination e*hl.pair

set_option maxHeartbeats 1200000 in
theorem Reads.input (h : Reads σ E G U L A F D J z p e) (hp : Profile E G U L A J F D)
    (hl : Lead E G J z p e) (hf : F.coeff 0 = 1) :
    Solution σ system := by
  intro n k
  rw [system]
  by_cases hn : n ≤ 4
  swap
  · rw [ite_eq_right hn];rfl
  rw [ite_eq_left hn]
  by_cases a0 : k < 12
  · rw [ite_eq_left a0]
    exact h.jacobian hp hn _
  rw [ite_eq_right a0]
  by_cases a1 : k < 16
  · rw [ite_eq_left a1]
    rw [product,equation_value,mix_unit (P := E) (Q := U)
      (fun i hi j hj => h.left _ (by omega) _) (fun i hi j hj => h.first _ (by omega) _ (by omega)),
      h.right _ hn,Int.cast_one,one_mul,hp.first n hn _ (by omega),sub_self]
  rw [ite_eq_right a1]
  by_cases a2 : k < 22
  · rw [ite_eq_left a2]
    rw [product,equation_value,mix_unit (P := E) (Q := E)
      (fun i hi j hj => h.left _ (by omega) _) (fun i hi j hj => h.left _ (by omega) _),
      h.power _ hn _ (by omega),Int.cast_one,one_mul,sq,sub_self]
  rw [ite_eq_right a2]
  by_cases a3 : k < 28
  · rw [ite_eq_left a3]
    rw [product,equation_value,mix_unit (P := G) (Q := G)
      (fun i hi j hj => h.right _ (by omega) _) (fun i hi j hj => h.right _ (by omega) _),
      h.square _ hn _ (by omega),Int.cast_one,one_mul,sq,sub_self]
  rw [ite_eq_right a3]
  by_cases a4 : k < 34
  · rw [ite_eq_left a4]
    rw [product,equation_value,mix_unit (P := E^2) (Q := L)
      (fun i hi j hj => h.power _ (by omega) _ (by omega)) (fun i hi j hj => h.second _ (by omega) _ (by omega)),
      h.square _ hn _ (by omega),Int.cast_one,one_mul,hp.square n hn _ (by omega),sub_self]
  rw [ite_eq_right a4]
  by_cases a5 : k < 40
  · rw [ite_eq_left a5]
    rw [product,equation_value,mix_unit (P := G) (Q := A)
      (fun i hi j hj => h.right _ (by omega) _) (fun i hi j hj => h.third _ (by omega) _ (by omega)),
      h.power _ hn _ (by omega),Int.cast_one,one_mul,hp.inverse n hn _ (by omega),sub_self]
  rw [ite_eq_right a5]
  have h₁ (i) (hi : i ≤ n) : value σ (fi i) = F.coeff i := h.base _ (by omega)
  have h₂ (i) (hi : i ≤ n) : value σ (pi i 0) = (F^3).coeff i :=
    (h.left _ (by omega) _).trans (hp.firstColumn _)
  by_cases a6 : k = 40
  · rw [ite_eq_left a6]
    rw [equation_value,scalar_unit h₁ h₁,h.quad _ hn,sq,sub_self]
  rw [ite_eq_right a6]
  by_cases a7 : k = 41
  · rw [ite_eq_left a7]
    rw [equation_value,scalar_unit h₁ (B := F^2) (fun i hi => h.quad _ (by omega)),
      h₂ n le_rfl,← pow_succ',sub_self]
  rw [ite_eq_right a7]
  by_cases a8 : k = 42
  · rw [ite_eq_left a8]
    rw [equation_value,scalar_unit h₁ h₂,h.right _ hn,hp.secondColumn,← pow_succ',sub_self]
  rw [ite_eq_right a8]
  by_cases a9 : k = 43
  · rw [ite_eq_left a9]
    rw [equation_value,scalar_value h₂ (B := D) (fun i hi => h.delta _ (by omega)),h.left _ hn,
      hp.variation,mean_coeff]
    push_cast
    rw [sub_self]
  rw [ite_eq_right a9]
  by_cases a10 : k = 44 ∧ n ≤ 3
  · rw [ite_eq_left a10]
    rw [show ∀ r s, rowValue σ (r++s) = rowValue σ r + rowValue σ s by
      intros; simp [rowValue],mix_unit (P := G^2) (Q := G)
        (fun i hi j hj => h.square _ (by omega) _ (by omega)) (fun i hi j hj => h.right _ (by omega) _),
      mix_unit (P := E^2) (Q := E^2)
        (fun i hi j hj => h.power _ (by omega) _ (by omega))
        (fun i hi j hj => h.power _ (by omega) _ (by omega)),
      ← pow_succ,← pow_add,hp.diagonal _ (by omega)]
    simp
  rw [ite_eq_right a10]
  by_cases a11 : k = 45 ∧ n = 4
  · rw [ite_eq_left a11]
    simp only [rowValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Int.cast_one,Int.cast_ofNat,value_one,one_mul,mul_one,add_zero,
      h.second 4 le_rfl 5 le_rfl,h.third 4 le_rfl 5 le_rfl]
    exact hp.final
  rw [ite_eq_right a11]
  by_cases a12 : n = 0
  · rw [ite_eq_left a12]
    exact h.start hl hf _
  rw [ite_eq_right a12]
  rfl

end Board

end J2.Orbit360
