module

public import J2.GD.Jet.Clock
public import J2.GD.Count

/-! # The signed moments on all nonzero roots of a polynomial clock -/

@[expose] public section
noncomputable section
open Polynomial
open scoped Classical
namespace J2
open GD

variable {K : Type*} [Field K] [CharZero K] {f S : Polynomial K} {u z : K}
  {m n : ℕ}

/-- A clock has simple roots, including its roots outside the mother. -/
theorem Clock.simple (h : Clock m n f S u) (hz : S.IsRoot z) :
    S.rootMultiplicity z = 1 := by
  apply simple_order hz.eq_zero
  by_cases hf : f.IsRoot z
  · exact right_ne_zero_of_mul ((h.at_root hf).2.trans_ne h.source)
  intro hd
  have he := congrArg (eval z) h.eqn
  simp only [eval_sub,eval_mul,eval_C,hz.eq_zero,hd,mul_zero,zero_mul,sub_zero] at he
  exact mul_ne_zero h.source hf he.symm

theorem Clock.support (h : Clock m n f S u) :
    f.roots.toFinset ⊆ S.roots.toFinset := by
  intro a ha
  simp only [Multiset.mem_toFinset,mem_roots h.nz,mem_roots h.nonzero] at ha ⊢
  exact (h.at_root ha).1

namespace GD

def orders (f : Polynomial K) (xs : List K) :=
  xs.map (fun z => f.rootMultiplicity z)

def weights (m n : ℕ) (f : Polynomial K) (xs : List K) (j : ℕ) :=
  xs.map (fun z => ((m:K)*f.rootMultiplicity z-n)*z^j)

structure Nodes (m n d : ℕ) (f : Polynomial K) (xs : List K) : Prop where
  distinct : (0 :: xs).Nodup
  cover : ∀ z : K, z ≠ 0 → 0 < f.rootMultiplicity z → z ∈ xs
  length : xs.length+1 = d
  sorted : (orders f xs).Pairwise (· ≥ ·)
  total : (orders f xs).sum + f.rootMultiplicity 0 = f.natDegree
  factors : f = X^(f.rootMultiplicity 0) *
    (xs.map fun z => (X-C z)^(f.rootMultiplicity z)).prod
  moments : ∀ j, 0 < j → j+1 < d → (weights m n f xs j).sum = 0

end GD

variable [IsAlgClosed K]

theorem Clock.nodes (h : Clock m n f S u) (hf : f.Monic) (hs : S.Monic)
    (hd : 0 < f.natDegree) (hz : S.IsRoot 0) :
    ∃ xs, Nodes m n S.natDegree f xs := by
  have h₀ : 0 ∈ S.roots.toFinset := by simpa [mem_roots h.nonzero]
  let w := S.roots.toFinset.erase 0
  let r := fun i j : K => f.rootMultiplicity i ≥ f.rootMultiplicity j
  let : Std.Total r := ⟨fun _ _ => le_total _ _⟩
  let : IsTrans K r := ⟨fun _ _ _ h₁ h₂ => h₂.trans h₁⟩
  let xs := w.toList.insertionSort r
  have perm : xs.Perm w.toList := List.perm_insertionSort _ _
  have hxs : xs.toFinset = w := by ext z; simp [perm.mem_iff]
  have hn : (0::xs).Nodup := by
    rw [List.nodup_cons,perm.mem_iff,Finset.mem_toList]
    exact ⟨Finset.notMem_erase _ _,perm.nodup_iff.mpr w.nodup_toList⟩
  have hw : (0::xs).toFinset = S.roots.toFinset := by
    rw [List.toFinset_cons,hxs,Finset.insert_erase h₀]
  have simple (z : K) (hz : z ∈ S.roots.toFinset) : S.rootMultiplicity z = 1 :=
    h.simple (by simpa [mem_roots h.nonzero] using hz)
  have outside (z : K) (hz : z ∉ f.roots.toFinset) : f.rootMultiplicity z = 0 :=
    Nat.eq_zero_of_not_pos (mt (GD.root_mem h.nz).mpr hz)
  refine ⟨xs,hn,?_,?_,List.pairwise_map.mpr (List.pairwise_insertionSort r _),?_,?_,?_⟩
  · intro z hz' hr
    rw [← List.mem_toFinset,hxs]
    exact Finset.mem_erase.mpr ⟨hz',h.support ((root_mem h.nz).mpr hr)⟩
  · have he := degree_sum S
    rw [Finset.sum_congr rfl simple,Finset.sum_const,smul_eq_mul,mul_one,← hw,
      List.toFinset_card_of_nodup hn,List.length_cons] at he
    exact he
  · rw [← degree_sum f,Finset.sum_subset h.support (fun z _ h => outside z h),
      ← hw,List.sum_toFinset _ hn,List.map_cons,List.sum_cons,add_comm]
    rfl
  · have he := (IsAlgClosed.splits f).eq_prod_roots_of_monic hf
    rw [Finset.prod_multiset_map_count] at he
    simp only [count_roots] at he
    rw [Finset.prod_subset h.support (fun z _ h => by rw [outside z h,pow_zero]),
      ← hw,List.prod_toFinset _ hn,List.map_cons,List.prod_cons,map_zero,sub_zero] at he
    exact he
  · intro j hj hu
    have he := h.moments hf hs hd hj hu
    rw [Finset.sum_subset h.support (fun z _ h => by rw [outside z h,Nat.cast_zero,zero_mul]),
      Finset.mul_sum,Finset.mul_sum,← sub_eq_zero,← Finset.sum_sub_distrib] at he
    have ht : (weights m n f (0::xs) j).sum = 0 := by
      rw [weights,← List.sum_toFinset _ hn,hw,← he]
      apply Finset.sum_congr rfl
      intro y hy
      rw [simple y hy,Nat.cast_one,one_mul,sub_mul,mul_assoc]
    simpa [weights,hj.ne'] using ht

end J2
