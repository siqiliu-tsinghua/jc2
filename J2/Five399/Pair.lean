module

public import J2.Five399.Balance

/-! # Two quintuple orbits and the remaining quadratic factor -/

@[expose] public section
noncomputable section
namespace J2.Five399
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD
open scoped Classical

variable {w t e x₁ x₂ r s : K}

variable [CharZero K] [IsAlgClosed K]

variable {g₀ : K → K}

omit [IsAlgClosed K] in
theorem Balance.nonzero (h : Balance f l g₀ J) (hj : J ≠ 0) (hl : l ≠ 0) (hn : l.eval 0 ≠ 0)
    (ha : l.rootMultiplicity a = 5) : g₀ a ≠ 0 := by
  obtain ⟨z,_,hv⟩ := h.heavy a ha
  have ha' : a ≠ 0 := by
    intro he
    rw [he] at ha
    exact hn ((rootMultiplicity_pos hl).mp (by rw [ha]; decide : 0 < l.rootMultiplicity 0))
  intro he
  simp [he,ha',hj] at hv

omit [IsAlgClosed K] in
theorem Balance.partner (h : Balance f l g₀ J) (hj : J ≠ 0) (hl : l ≠ 0) (hn : l.eval 0 ≠ 0)
    (ha : l.rootMultiplicity a = 5) : ∃ b, b ≠ a ∧ l.rootMultiplicity b = 5 := by
  by_contra! he
  have ht := h.sum
  rw [Finset.sum_eq_single_of_mem a ((root_mem hl).mpr (by omega)) (fun b hb hba =>
    h.light b hb (he b hba))] at ht
  exact h.nonzero hj hl hn ha ht

def pair (a b : K) := (X-C a)*(X-C b)

omit [IsAlgClosed K] [CharZero K] in
theorem pair_monic (a b : K) : (pair a b).Monic := (monic_X_sub_C _).mul (monic_X_sub_C _)

omit [IsAlgClosed K] [CharZero K] in
theorem pair_degree (a b : K) : (pair a b).natDegree = 2 := by
  rw [pair,(monic_X_sub_C _).natDegree_mul (monic_X_sub_C _),natDegree_X_sub_C,natDegree_X_sub_C]

omit [IsAlgClosed K] [CharZero K] in
theorem factor_pair (hm : l.Monic) (hd : l.natDegree = 12) (ha : l.rootMultiplicity a = 5)
    (hb : l.rootMultiplicity b = 5) (hne : b ≠ a) :
    ∃ L : K[X], L.Monic ∧ L.natDegree = 2 ∧ l = pair a b^5*L ∧ L.eval a ≠ 0 ∧ L.eval b ≠ 0 := by
  obtain ⟨T,ht,ht'⟩ := order_factor hm.ne_zero a
  rw [ha] at ht
  have h₁ := (monic_X_sub_C a).pow 5
  have h₂ := (monic_X_sub_C b).pow 5
  have hm' := h₁.of_mul_monic_left (show ((X-C a)^5*T).Monic by rwa [← ht])
  rw [ht,rootMultiplicity_mul (mul_ne_zero h₁.ne_zero hm'.ne_zero),
    rootMultiplicity_eq_zero (by simp [IsRoot,sub_ne_zero.mpr hne]),zero_add] at hb
  obtain ⟨L,hl,hl'⟩ := order_factor hm'.ne_zero b
  rw [hb] at hl
  have hm'' := h₂.of_mul_monic_left (show ((X-C b)^5*L).Monic by rwa [← hl])
  have hp : l = pair a b^5*L := by rw [ht,hl,pair,mul_pow,mul_assoc]
  refine ⟨L,hm'',?_,hp,?_,hl'⟩
  · rw [hp,((pair_monic a b).pow 5).natDegree_mul hm'',natDegree_pow,pair_degree] at hd
    omega
  rw [hl,eval_mul] at ht'
  exact right_ne_zero_of_mul ht'

omit [IsAlgClosed K] [CharZero K] in
theorem Balance.cancel (h : Balance f l g₀ J) (hl : l ≠ 0) (ha : l.rootMultiplicity a = 5)
    (hb : l.rootMultiplicity b = 5) (hne : b ≠ a)
    (hd : L.natDegree = 2) (he : l = pair a b^5*L) :
    g₀ a+g₀ b = 0 := by
  have hu : ({a,b}:Finset K) ⊆ l.roots.toFinset := by
    have ha' : a ∈ l.roots.toFinset := (root_mem hl).mpr (by omega)
    have hb' : b ∈ l.roots.toFinset := (root_mem hl).mpr (by omega)
    simp [Finset.insert_subset_iff,ha',hb']
  rw [← Finset.sum_pair hne.symm,← h.sum]
  refine Finset.sum_subset hu fun z hz hn => h.light z hz ?_
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
  rw [he] at hl ⊢
  rw [rootMultiplicity_mul hl,rootMultiplicity_eq_zero
    (by simp [IsRoot,pair,sub_ne_zero.mpr hn.1,sub_ne_zero.mpr hn.2]),zero_add]
  have := order_le_degree L z
  omega

end J2.Five399
