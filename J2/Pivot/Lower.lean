module

public import J2.Pivot.Blocks

/-! # Bounding a product on all finite discs by any common-derivative degree bound -/

@[expose] public section
noncomputable section
namespace J2.Pivot
open Polynomial

open scoped Classical
variable {K L : Type*} [Field K] [Field L]
namespace Point
variable {h : Point K L} {P Q : Polynomial h.O} {F G : Polynomial L} {f g : Polynomial K}
    {s t : Multiset L} {a b : K} {u v : L}
variable {m : ℕ} {d : Polynomial K}

def Separation (h : Point K L) (F G : Polynomial L) (m : ℕ) : Prop :=
  ∀ z, h.ν z ≤ 1 → h.r^m ≤ max (h.ν (F.eval z)) (h.ν (G.eval z))

theorem Separation.swap (hs : h.Separation F G m) : h.Separation G F m := by
  intro z hz
  rw [max_comm];exact hs z hz

theorem Separation.of_eq {J : K} (hj : J ≠ 0)
    (he : ∀ z, h.ν z ≤ 1 → ∃ p q, h.ν p ≤ 1 ∧ h.ν q ≤ 1 ∧
      p*F.eval z-q*G.eval z = h.ι J*h.e^m) : h.Separation F G m := by
  intro z hz
  obtain ⟨p,q,hp,hq,hh⟩ := he z hz
  have hu := h.ν.map_sub (p*F.eval z) (q*G.eval z)
  rw [hh,map_mul,h.constant hj,one_mul,map_pow,map_mul,map_mul] at hu
  exact hu.trans (max_le_max (mul_le_of_le_one_left zero_le hp)
    (mul_le_of_le_one_left zero_le hq))

variable [IsAlgClosed L]

theorem lower_one (hp : h.Lift F f) (hf : f ≠ 0) (hs : h.Separation F G m) (a : K) :
    h.r^(m*f.rootMultiplicity a) ≤ h.weight (h.block a F.roots) G := by
  rw [← hp.count hf,pow_mul]
  apply weights_lower
  intro z hz
  obtain ⟨hz,hu⟩ := mem_block.mp hz
  have hv := hs z hu.le
  rw [show F.eval z = 0 from (mem_roots (hp.nz hf)).mp hz,map_zero,max_eq_right zero_le] at hv
  exact hv

theorem lower_two (hp : h.Lift F f) (hq : h.Lift G g) (hf : f ≠ 0) (hg : g ≠ 0)
    (hs : h.Separation F G m) (a : K) :
    h.r^(m*min (f.rootMultiplicity a) (g.rootMultiplicity a)) ≤
      h.weight (h.block a F.roots) G := by
  rcases le_total (f.rootMultiplicity a) (g.rootMultiplicity a) with h₁|h₁
  · rw [min_eq_left h₁];exact lower_one hp hf hs a
  rw [min_eq_right h₁,weight_swap hp hq hf hg]
  exact lower_one hq hg hs.swap a

theorem lower_sum (hp : h.Lift F f) (hq : h.Lift G g) (hf : f ≠ 0) (hg : g ≠ 0)
    (hs : h.Separation F G m) (S : Finset K) :
    h.r^(m*∑ a ∈ S, min (f.rootMultiplicity a) (g.rootMultiplicity a)) ≤
      h.weight (h.pieces F S) G := by
  induction S using Finset.induction_on with
  | empty => simp [pieces,weight]
  | @insert a S ha ih =>
    rw [pieces] at ih ⊢
    rw [Finset.sum_insert ha,Finset.sum_insert ha,mul_add,pow_add,weights_sum]
    exact mul_le_mul' (lower_two hp hq hf hg hs a) ih

omit [IsAlgClosed L] in
theorem sum_bound [IsAlgClosed K] (d : Polynomial K) (S : Finset K) :
    ∑ a ∈ S, d.rootMultiplicity a ≤ d.natDegree := by
  refine le_trans (Finset.sum_le_sum_of_subset (t := S ∪ d.roots.toFinset)
    Finset.subset_union_left) ?_
  rw [← count_all d,Finset.sum_subset (f := fun a => d.rootMultiplicity a)
    (show d.roots.toFinset ⊆ S ∪ d.roots.toFinset from Finset.subset_union_right)
    (fun a _ ha => by
      rw [← count_roots]
      exact Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr ha))]

theorem lower [IsAlgClosed K] (hp : h.Lift F f) (hq : h.Lift G g) (hf : f ≠ 0) (hg : g ≠ 0)
    (hs : h.Separation F G m)
    (hc : ∀ a, min (f.rootMultiplicity a) (g.rootMultiplicity a) ≤ d.rootMultiplicity a) :
    h.r^(m*d.natDegree) ≤ h.weight (h.part F f) G := by
  refine le_trans ?_ (lower_sum hp hq hf hg hs f.roots.toFinset)
  apply (pow_le_pow_iff_right_of_lt_one₀ h.rp h.small).mpr
  exact Nat.mul_le_mul_left _ ((Finset.sum_le_sum fun a _ => hc a).trans (sum_bound d _))

theorem lower_combo [IsAlgClosed K] (hp : h.Lift F f) (hq : h.Lift G g)
    (hf : f ≠ 0) (hg : g ≠ 0) (hs : h.Separation F G m)
    {A B : Polynomial K} (hd : d ≠ 0) (he : d = A*f-B*g) :
    h.r^(m*d.natDegree) ≤ h.weight (h.part F f) G := by
  refine lower hp hq hf hg hs fun a => (le_rootMultiplicity_iff hd).mpr ?_
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_right
    ((le_rootMultiplicity_iff hf).mp (min_le_left _ _)) _)
    (dvd_mul_of_dvd_right ((le_rootMultiplicity_iff hg).mp (min_le_right _ _)) _)

end Point

end J2.Pivot
