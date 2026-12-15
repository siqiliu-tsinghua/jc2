module

public import J2.TwoEights.NoPair

/-! # Normalizing the two endpoint values of the residual sextic -/

@[expose] public section
noncomputable section
namespace J2.TwoEights
open Polynomial Poles

open TwoTwentyEight SexticClock Eightfold
variable {K : Type*} [Field K] {A L M T F S : K[X]} {u v t z w : K}

theorem peel_slot {n : ℕ} (hd : A.natDegree ≤ n+2)
    (h₀ : A.eval 0 = u-v) (h₁ : A.eval 1 = u+v) :
    ∃ L, L.natDegree ≤ n ∧ A = slot u v L := by
  obtain ⟨L,hL⟩ := LightEight.at_both (F := A-(C u+V K*C v))
    (by simp [h₀,V,sub_eq_add_neg]) (by rw [eval_sub,h₁]; simp [V]; ring)
  refine ⟨L,?_,by unfold slot; linear_combination hL⟩
  by_cases hn : L = 0
  · simp [hn]
  have he : (C u+V K*C v).natDegree ≤ n+2 := by
    apply le_trans (b := 1) _ (by omega)
    unfold V
    compute_degree
  have ht := (natDegree_sub_le ..).trans (max_le hd he)
  rw [hL,natDegree_mul span_monic.ne_zero hn,span_degree] at ht
  omega

variable [CharZero K]

theorem sextic_form (hd : A.natDegree ≤ 6)
    (h₀ : A.eval 0 = 1-z) (h₁ : A.eval 1 = 1+z) :
    ∃ a b c d e, A = sextic z a b c d e := by
  obtain ⟨L,hl,he⟩ := peel_slot (n := 4) hd h₀ h₁
  let a := (L.eval 0+L.eval 1)/2
  let b := (L.eval 1-L.eval 0)/2
  obtain ⟨R,hr,hr'⟩ := peel_slot (n := 2) hl (u := a) (v := b)
    (by unfold a b; ring) (by unfold a b; ring)
  obtain ⟨c,e,d,hd'⟩ := degree_two hr
  refine ⟨a,b,c,d,e,?_⟩
  rw [he,hr',hd']
  unfold sextic slot
  ring

theorem sum_ne (hv : v ≠ 0) (ho : Angle.Opposite u v) : u+v ≠ 0 := by
  intro he
  rw [eq_neg_of_add_eq_zero_left he] at ho
  unfold Angle.Opposite at ho
  have ht : 800*v^6 = 0 := by linear_combination ho
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hv) ht

theorem coordinates (hv : v ≠ 0) (ho : Angle.Opposite u v) :
    ∃ k z : K, k ≠ 0 ∧ k*u = 1-z ∧ k*v = 1+z ∧ Angle.Opposite (1-z) (1+z) := by
  have hn := sum_ne hv ho
  let k := 2/(u+v)
  let z := (v-u)/(u+v)
  have ha : k*u = 1-z := by unfold k z; field_simp; ring
  have hb : k*v = 1+z := by unfold k z; field_simp; ring
  refine ⟨k,z,div_ne_zero (by norm_num) hn,ha,hb,?_⟩
  rw [← ha,← hb]
  unfold Angle.Opposite at *
  linear_combination k^6*ho

end J2.TwoEights
