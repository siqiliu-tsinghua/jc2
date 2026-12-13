module

public import J2.Cluster.Parent

/-!
# Conditions on a full allocation at a true split

There are b copies of each nonzero orbit order. The order at zero
contributes once. The same formulas include an unramified cut (b = 1).
-/

@[expose] public section
noncomputable section
open Polynomial
open scoped Classical
namespace J2.Cluster
open Opposite GD

def present (i : ℕ) := if i = 0 then 0 else 1

def legal (b d e k j : ℕ) (l : List ℕ) : Bool :=
  let roots := present j + b*l.length
  let delta := common d (e*j :: l.map (e*·))
  decide (1 < roots ∧ roots ≤ e*k/d ∧ delta < d ∧
    delta*(e*k/d-1) ≤ e*j-d + b*excess e d l)

variable {K : Type*} [Field K] {f L S : Polynomial K} {c : K}
  {b d e k j i : ℕ}

theorem root_count (hf : f ≠ 0) :
    ∑ z ∈ f.roots.toFinset, present (f.rootMultiplicity z) = f.roots.toFinset.card := by
  calc
    _ = ∑ _z ∈ f.roots.toFinset, (1:ℕ) := by
      apply Finset.sum_congr rfl
      intro z hz
      exact ite_eq_right ((root_mem hf).mp hz).ne'
    _ = _ := by simp

variable [CharZero K] [IsAlgClosed K]

omit [CharZero K] in
theorem root_many (hk : 0 < f.natDegree)
    (hm : ∀ z : K, f.rootMultiplicity z ≠ f.natDegree) :
    1 < f.roots.toFinset.card := by
  have hs := degree_sum f
  by_contra! hh
  rcases hh.eq_or_lt with he|he
  · obtain ⟨z,hz⟩ := Finset.card_eq_one.mp he
    rw [hz,Finset.sum_singleton] at hs
    exact hm z hs
  rw [Finset.card_eq_zero.mp (show f.roots.toFinset.card = 0 by omega),Finset.sum_empty] at hs
  omega

theorem allocation (h : Clock e d f S c) (ho : Orbits f L b j)
    (hk : f.natDegree = k) (hp : 0 < k) (hm : ∀ z : K, f.rootMultiplicity z ≠ k) :
    legal b d e k j (masses L) = true := by
  have hf := h.nz
  have h₀ : 0 < f.natDegree := by omega
  have h₁ : 1 < S.natDegree := by
    by_contra! ht
    obtain ⟨x,hx⟩ := h.linear_root h₀ ht
    exact hm x (hx.trans hk)
  have he : e*k/d = S.natDegree := by
    rw [← hk,h.degree h₀ h₁,Nat.mul_div_cancel_left _ h.den]
  have hh := ho.sum present rfl
  rw [root_count hf,root_count ho.ne,ho.order_zero] at hh
  have hl : (masses L).length = L.roots.toFinset.card := by
    rw [masses,List.length_insertionSort,List.length_map,Finset.length_toList]
  let δ := common d (e*j :: (masses L).map (e*·))
  have hd : δ ∣ d := common_dvd _ _
  have hall (z : K) : δ ∣ e*f.rootMultiplicity z := by
    by_cases hz : z = 0
    · rw [hz,ho.order_zero]; exact Nat.gcd_dvd_left _ _
    rw [ho.order hz]
    exact (Nat.gcd_dvd_right _ _).trans (order_dvd ho.ne _)
  have hx := h.excess h₀ (common_pos h.den (e*j :: (masses L).map (e*·))) hd hall
  rw [ho.sum (fun i => e*i-d) (by simp),ho.order_zero,← masses_sum L (fun i => e*i-d)] at hx
  simp only [legal,he,hl,← hh,decide_eq_true_eq]
  refine ⟨root_many h₀ (by rwa [hk]),?_,lt_of_le_of_ne (Nat.le_of_dvd h.den hd) ?_,hx⟩
  · rw [← rad_degree]
    exact natDegree_le_of_dvd (rad_dvd hf fun _ hz => (h.at_root hz).1) h.nonzero
  · intro hδ
    obtain ⟨x,hh⟩ := h.integral_orders h₀ (fun z => hδ ▸ hall z)
    exact hm x (hh.trans hk)

end J2.Cluster
