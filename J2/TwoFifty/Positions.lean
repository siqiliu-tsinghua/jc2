module

public import J2.TwoFifty.Clock
public import J2.Cover.Masses

/-! # Recovering two triple orbits and the remaining simple orbit -/

@[expose] public section
noncomputable section
namespace J2.TwoFifty
open Polynomial

open GD.Double35
open Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {f L : Polynomial K}
    {a b z : K}

theorem samples (h : Orbits f L 2 1) (hm : masses L = [3,3,1]) :
    ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ a^2 ≠ b^2 ∧
      L.rootMultiplicity (a^2) = 3 ∧ L.rootMultiplicity (b^2) = 3 ∧
      ∀ w : K, w^2 ≠ a^2 → w^2 ≠ b^2 → f.rootMultiplicity w ≤ 1 := by
  classical
  let t := L.roots.toFinset.filter (fun w => 1 < L.rootMultiplicity w)
  have ht (a : K) : a ∈ t ↔ 1 < L.rootMultiplicity a := by
    rw [Finset.mem_filter,GD.root_mem h.ne,and_iff_right_of_imp (fun h => by omega)]
  have hs : t.card = 2 := by
    have hh := masses_sum L (fun n => if 1 < n then 1 else 0)
    rw [hm,Finset.sum_boole,Nat.cast_id] at hh
    exact hh.symm
  obtain ⟨x,y,hn,he⟩ := Finset.card_eq_two.mp hs
  have hu (w : K) (hw : w ∈ t) : ∃ a : K, a ≠ 0 ∧ a^2 = w ∧ L.rootMultiplicity w = 3 := by
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq w (by decide : 0 < 2)
    have hi := (masses_mem L).mpr ⟨w,(Finset.mem_filter.mp hw).1,rfl⟩
    have hp := (ht w).mp hw
    simp [hm] at hi
    refine ⟨a,?_,ha,by omega⟩
    rintro rfl
    simp at ha
    rw [← ha,rootMultiplicity_eq_zero h.nz] at hp
    omega
  obtain ⟨a,ha,rfl,hx⟩ := hu x (by rw [he]; simp)
  obtain ⟨b,hb,rfl,hy⟩ := hu y (by rw [he]; simp)
  refine ⟨a,b,ha,hb,hn,hx,hy,?_⟩
  intro w hw h'
  by_cases hz : w = 0
  · rw [hz,h.order_zero]
  rw [h.order hz]
  exact le_of_not_gt (by rw [← ht,he]; simp [hw,h'])

omit [CharZero K] [IsAlgClosed K] in
theorem pair_eq (a : K) : pair a = X^2-C (a^2) := by
  rw [pair,map_neg,map_pow]
  ring

omit [CharZero K] in
theorem split (h : Orbits f L 2 1) (hm : masses L = [3,3,1]) (hl : L.Monic)
    (hn : a^2 ≠ b^2) (ha : L.rootMultiplicity (a^2) = 3)
    (hb : L.rootMultiplicity (b^2) = 3) :
    ∃ z : K, f = (pair a*pair b)^3*(X*(X^2-C z)) := by
  obtain ⟨z,_,hz⟩ := (masses_mem L).mp (show 1 ∈ masses L by simp [hm])
  have h₁ : z ≠ a^2 := by rintro rfl; omega
  have h₂ : z ≠ b^2 := by rintro rfl; omega
  have hd := masses_total L
  rw [hm] at hd
  let T := (X-C (a^2))*(X-C (b^2))
  have hp : T^3 ∣ L := by
    have hc : IsCoprime (X-C (a^2)) (X-C (b^2)) :=
      Residue.coprime_linear (by simp [sub_eq_zero,hn])
    unfold T
    rw [mul_pow]
    exact hc.pow.mul_dvd (by rw [← ha]; exact pow_rootMultiplicity_dvd L _)
      (by rw [← hb]; exact pow_rootMultiplicity_dvd L _)
  have hc : IsCoprime (X-C z) (T^3) := Residue.coprime_linear (by simp [T,sub_eq_zero,h₁,h₂])
  have hq := hc.mul_dvd (dvd_iff_isRoot.mpr ((rootMultiplicity_pos hl.ne_zero).mp
    (by rw [hz]; decide))) hp
  have ht := (monic_X_sub_C (a^2)).mul (monic_X_sub_C (b^2))
  have he : L = (X-C z)*T^3 := by
    apply eq_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C z).mul (ht.pow 3)) hl hq
    rw [(monic_X_sub_C z).natDegree_mul (ht.pow 3),natDegree_pow,
      (monic_X_sub_C _).natDegree_mul (monic_X_sub_C _),natDegree_X_sub_C,
      natDegree_X_sub_C,natDegree_X_sub_C,← hd]
    decide
  refine ⟨z,?_⟩
  rw [h.split,he,pair_eq,pair_eq]
  simp only [T,map_mul,map_pow,map_sub,expand_X,expand_C]
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem leading (a b z : K) :
    ∃ g, (pair a*pair b)^3*(X*(X^2-C z)) = (X-C a)^3*g ∧
      (g : Polynomial K).eval a = 8*a^4*(a^2-b^2)^3*(a^2-z) := by
  refine ⟨((X-C (-a))*pair b)^3*(X*(X^2-C z)),?_,?_⟩
  · rw [pair]
    ring
  simp only [eval_mul,eval_X,eval_pow,eval_sub,eval_C,eval_pair]
  ring

theorem unequal {S : Polynomial K} (h : Clock 3 5 f S 1)
    (hf : f = (pair a*pair b)^3*(X*(X^2-C z))) (hn : a^2 ≠ b^2)
    (ho : ∀ w : K, w^2 = a^2 ∨ w^2 = b^2 → f.rootMultiplicity w = 3)
    (hl : ∀ w : K, w^2 ≠ a^2 → w^2 ≠ b^2 → f.rootMultiplicity w ≤ 1) :
    8*a^4*(a^2-b^2)^3*(a^2-z) ≠ 8*b^4*(b^2-a^2)^3*(b^2-z) := by
  intro he
  have hc : (X^2-C z).Monic := monic_X_pow_sub_C _ (by decide)
  have hs (w : K) : (pair a*pair b).IsRoot w ↔ w^2 = a^2 ∨ w^2 = b^2 := by
    rw [IsRoot,eval_mul,eval_pair,eval_pair,mul_eq_zero,sub_eq_zero,sub_eq_zero]
  obtain ⟨G,dG,hG⟩ := reduce h ((pair_monic a).mul (pair_monic b))
    (monic_X.mul hc) (by rw [(pair_monic a).natDegree_mul (pair_monic b),pair_degree,pair_degree])
    (by rw [monic_X.natDegree_mul hc,natDegree_X,natDegree_X_pow_sub_C]) hf
    (fun w hw => ho w ((hs w).mp hw)) (by
      intro w hw
      rw [hs,not_or] at hw
      exact hl w hw.1 hw.2)
  rw [show pair a*pair b = X^4-C (a^2+b^2)*X^2+C (a^2*b^2) by
    rw [pair_eq,pair_eq,map_add,map_mul]; ring] at hG
  apply rows _ dG hG
  apply mul_left_cancel₀ (show 8*(a^2-b^2)^3 ≠ 0 by
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr hn)))
  linear_combination he

end J2.TwoFifty
