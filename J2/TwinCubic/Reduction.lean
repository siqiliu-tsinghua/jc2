module

public import J2.TwinCubic.Clock
public import J2.Poles.Nodes

/-! # Reduction to a cubic clock for two triple roots and three simple roots -/

@[expose] public section
noncomputable section
namespace J2.TwinCubic
open Polynomial Poles TwoRoots

variable {K : Type*} [Field K] [CharZero K]
    {a b c d e p q r s t u v w z x y J : K}
    {M G H S f : K[X]}

variable [IsAlgClosed K]

theorem reduce {m n k A B : ℕ} (h : Clock m n f S 1) (hh : H.Monic) (hm : M.Monic)
    (ht : 1 < H.natDegree+M.natDegree) (hf : f = H^(k+1)*M)
    (ho : ∀ z : K, f.rootMultiplicity z ≤ k+1) (hl : ∀ z : K, M.rootMultiplicity z ≤ 1)
    (ha : m*(k+1) = A+n) (hb : m+B = n) :
    ∃ G, m*f.natDegree = n*(H.natDegree+M.natDegree+G.natDegree) ∧
      reduced A B n H M G = 1 := by
  have hm' := hh.mul hm
  have hv : H*M ∣ S := by
    apply NinetyNine.Eight.dvd_orders hm'.ne_zero
    intro z
    have hz := ho z
    have h₀ := hl z
    have he : f.rootMultiplicity z = (k+1)*H.rootMultiplicity z+M.rootMultiplicity z := by
      rw [hf,rootMultiplicity_mul ((hh.pow _).mul hm).ne_zero,order_pow hh.ne_zero]
    rw [rootMultiplicity_mul hm'.ne_zero]
    by_cases hx : 0 < f.rootMultiplicity z
    · have hy := (rootMultiplicity_pos h.nz).mp hx
      have := (rootMultiplicity_pos h.nonzero).mpr (h.at_root hy).1
      by_cases hh : H.rootMultiplicity z = 0
      · omega
      have hi := Nat.mul_le_mul_left k (show 1 ≤ H.rootMultiplicity z by omega)
      rw [Nat.succ_mul] at he
      rw [mul_one] at hi
      omega
    rw [Nat.succ_mul] at he
    omega
  obtain ⟨G,hg⟩ := hv
  have hs := h.nonzero
  rw [hg] at hs
  have dg : S.natDegree = H.natDegree+M.natDegree+G.natDegree := by
    rw [hg,natDegree_mul hm'.ne_zero (right_ne_zero_of_mul hs),hh.natDegree_mul hm]
  refine ⟨G,?_,?_⟩
  · rw [← dg]
    apply h.degree _ (by omega)
    rw [hf,(hh.pow _).natDegree_mul hm,natDegree_pow,Nat.succ_mul]
    omega
  have he := h.eqn
  have h₁ := congrArg (Nat.cast (R := K[X])) ha
  have h₂ := congrArg (Nat.cast (R := K[X])) hb
  push_cast at h₁ h₂
  rw [hf,hg,derivative_mul,derivative_pow,derivative_mul,derivative_mul] at he
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,map_add,map_natCast,map_one,one_mul] at he
  apply mul_left_cancel₀ h.nz
  rw [hf,reduced]
  linear_combination he - H^(k+1)*M^2*G*derivative H*h₁ - H^(k+2)*M*G*derivative M*h₂

theorem paired (h : Clock 8 9 f S 1) (hf : f.Monic) (hd : f.natDegree = 9)
    (ha : f.rootMultiplicity a = 3) (hb : f.rootMultiplicity b = 3) (hne : a ≠ b)
    (hl : ∀ x, x ≠ a → x ≠ b → f.rootMultiplicity x ≤ 1)
    (hj : J ≠ 0) (hp : TripleLaw J (amplitude f 3 a) r)
    (hq : TripleLaw J (amplitude f 3 b) (-r)) : False := by
  classical
  have he : group f 3 = {a,b} := by
    ext x
    rw [mem_group (by decide : 0 < 3),Finset.mem_insert,Finset.mem_singleton]
    by_cases h₁ : x = a
    · simp [h₁,ha]
    by_cases h₂ : x = b
    · simp [h₂,hb]
    have := hl x h₁ h₂
    simp [h₁,h₂]; omega
  obtain ⟨M,hm,hs,ho⟩ := group_factor hf (by decide : 0 < 3)
  have hu := nodes_monic (group f 3)
  have ht : (nodes (group f 3)).natDegree = 2 := by rw [nodes_degree,he]; simp [hne]
  have hm' : M.natDegree = 3 := by
    rw [hs,(hu.pow _).natDegree_mul hm,natDegree_pow,ht] at hd
    omega
  have hw (x : K) : f.rootMultiplicity x = 3 ∨ f.rootMultiplicity x ≤ 1 := by
    by_cases h₁ : x = a
    · exact .inl (h₁ ▸ ha)
    by_cases h₂ : x = b
    · exact .inl (h₂ ▸ hb)
    exact .inr (hl _ h₁ h₂)
  obtain ⟨G,hg,hg'⟩ := reduce (k := 2) h hu hm (by omega) hs
    (by intro x; have := hw x; omega)
    (by intro x; rw [ho]; have := hw x; split <;> omega) (A := 15) (B := 1) rfl rfl
  have eg : G.natDegree = 3 := by omega
  rw [nodes_amplitude ((mem_group (by decide)).mpr ha) hs] at hp
  rw [nodes_amplitude ((mem_group (by decide)).mpr hb) hs] at hq
  have he' : nodes (group f 3) = (X-C a)*(X-C b) := by rw [he,nodes,Finset.prod_pair hne]
  rw [he'] at hp hq hg'
  simp [derivative_mul] at hp hq
  exact obstruction hm' eg hg' hj hp hq

end J2.TwinCubic
