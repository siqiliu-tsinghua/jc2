module

public import J2.FivePairs.Tables

/-! # Exclusion of a fourfold origin together with five simple pairs -/

@[expose] public section
noncomputable section
namespace J2.FivePairs
open Polynomial Good GD IsLocalRing

variable {K : Type*} [Field K] {f g p : K[X]} {u r : K} {σ : ℕ → K}

open Check Certificate


variable [CharP K 17]

omit [CharP K 17] in
theorem shape_zero (h : Shape f u) (hs : σ 11 = u) : Check.eval σ shape = 0 := by
  have h₃ := at_power σ (by decide : Nat.Prime 11) (by decide : 11^3 = (1331:ℕ))
  have h₅ := at_power σ (by decide : Nat.Prime 11) (by decide : 11^5 = (161051:ℕ))
  norm_num [shape,Check.eval,value_prime σ (by decide : Nat.Prime 11),h₃,h₅,hs]
  linear_combination h.eq

theorem angle_zero (h : Quartic r) (hs : σ 7 = r) : Check.eval σ Certificate.angle = 0 := by
  have h₂ := at_power σ (by decide : Nat.Prime 7) (by decide : 7^2 = (49:ℕ))
  have h₃ := at_power σ (by decide : Nat.Prime 7) (by decide : 7^3 = (343:ℕ))
  have h₄ := at_power σ (by decide : Nat.Prime 7) (by decide : 7^4 = (2401:ℕ))
  norm_num [Certificate.angle,Check.eval,value_one,value_prime σ (by decide : Nat.Prime 7),h₂,h₃,h₄,hs]
  have hp : (17:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 17
  unfold Quartic at h
  linear_combination h-(13627*r^4-1366*r^3+2771*r^2-167*r+3)*hp

theorem Test.impossible (h : Test f g p r) (hn : g.coeff 2 = 1) : False := by
  let w := assignment p r (g.coeff 1)
  have hu : w 11 = g.coeff 1 := by simp [w,assignment]
  have hr : w 7 = r := by simp [w,assignment]
  have ht := h.shape hn
  have hF := first_table ht h.f0 h.df hu
  have hG := second_table h.toSmall hn hu
  have hD := ((factor_table hr).prod ((third_table (u := g.coeff 1) h).pow 3)).plus hG
  have hd : (reflect 4 f).natDegree = 4 := (reflected_monic
    ((coeff_zero_eq_eval_zero f).symm.trans h.f0) h.df).2.1
  have he : (C (3*r)*(reflect 3 p)^3+X^7*reflect 2 g).natDegree ≤ 9 := by
    refine (natDegree_add_le ..).trans (max_le ((natDegree_C_mul_le ..).trans ?_)
      (natDegree_mul_le.trans ?_))
    · have hh := natDegree_reflect_le (p := p) (N := 3) |>.trans (max_le le_rfl h.dp)
      rw [natDegree_pow]
      omega
    rw [natDegree_X_pow]
    exact Nat.add_le_add_left (natDegree_reflect_le.trans (max_le le_rfl h.dg)) _
  obtain ⟨hh,hl⟩ := hF.division hD hd.le he division
  have hz := eq_zero_of_dvd_of_natDegree_lt ((dvd_sub_right h.reverse).mp hh)
    (by rw [hd]; exact realize_lt _ (by decide) hl)
  apply Certificate.impossible (σ := w)
  apply Zeroes.append
  · intro s hs
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hs
    have hw := ModelsCoeffs.table w remainder i
    rw [Series.table,List.getElem?_eq_getElem hi,Option.getD_some,hz,coeff_zero] at hw
    exact hw
  exact ((Check.empty w).cons (shape_zero ht hu)).cons (angle_zero h.angle hr)

omit [CharP K 17] in
theorem Model.impossible [CharZero K] [IsAlgClosed K] (h : Model f g r) : False := by
  obtain ⟨A,hA⟩ := Good.over_prime K (by decide : Nat.Prime 17)
  let _ := Good.closed_residue A
  obtain ⟨_,_,_,hf⟩ := h.frame (A := A)
  obtain ⟨_,_,_,ht⟩ := hf.test
  obtain ⟨_,_,_,ht',hn⟩ := ht.monic_quad
  exact ht'.impossible hn

omit [CharP K 17] in
theorem no_five [CharZero K] [IsAlgClosed K] {P Q R : Plane K} {a b J : K} {L : K[X]}
    (h : SevenPairs.Input P Q R f J a b) (s : SevenPairs.Stage P Q a g)
    (ho : Split g L) : False := by
  obtain ⟨_,_,_,hm⟩ := model s h ho
  exact hm.impossible

end J2.FivePairs
