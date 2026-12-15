module

public import J2.Cover.Grid
public import J2.Residue.RootSum

/-! # Recover a single contributing orbit with or without a fixed point -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue

variable {K : Type*} [Field K] {P Q : Plane K} {f L : K[X]} {z : K}
    {a b i j k d m n u v E F N r : ℕ}

open scoped Classical

theorem Cover.Character.scale (h : Cover.Character u v E P) (c : K) :
    Cover.Character u v E (MvPolynomial.C c*P) := by
  intro t ht
  rw [dilate,map_mul,subst_C,mul_left_comm,← dilate,h t ht]

theorem Cover.Character.weight (h : Cover.Character u v E P) (hv : 0 < v) (d : ℕ) :
    Cover.Character u v (d*u+E) (y K^d*P) := by
  intro t ht
  have hh := h t ht
  unfold dilate at *
  have hn : t ≠ 0 := by intro hz; rw [hz,zero_pow hv.ne'] at ht; exact zero_ne_one ht
  have hc : MvPolynomial.C ((t^(u*d))⁻¹)*MvPolynomial.C (t^(u*d)) = (1 : Plane K) :=
    by rw [← map_mul,inv_mul_cancel₀ (pow_ne_zero _ hn),map_one]
  rw [map_mul,map_pow,subst_y,pow_add,mul_inv,mul_comm d u,map_mul,mul_pow,← map_pow,← pow_mul]
  linear_combination (MvPolynomial.C ((t^(u*d))⁻¹) * MvPolynomial.C (t^(u*d)))*(y K)^d * hh + (y K)^d*P*hc

variable [CharZero K] [IsAlgClosed K]

/-- The single list entry gives a representative, its multiplicity and
an exact description of the other nonzero roots. -/
theorem Orbits.one_class (h : Orbits f L b j) (hl : Opposite.masses L = [k]) :
    ∃ z : K, z ≠ 0 ∧ f.rootMultiplicity z = k ∧
      ∀ t : K, t ≠ 0 → 0 < f.rootMultiplicity t → t^b = z^b := by
  have hc : L.roots.toFinset.card = 1 := by
    simpa [Opposite.masses] using congrArg List.length hl
  obtain ⟨w,hw,he⟩ := (Opposite.masses_mem L).mp (by simp [hl] : k ∈ Opposite.masses L)
  have hn : w ≠ 0 := by
    intro e
    subst w
    exact h.nz ((mem_roots h.ne).mp (Multiset.mem_toFinset.mp hw))
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq w h.pp
  have h₀ : z ≠ 0 := fun e => hn (by rw [← hz,e,zero_pow h.pp.ne'])
  refine ⟨z,h₀,by rw [h.order h₀,hz,he],fun t ht hp => ?_⟩
  rw [h.order ht] at hp
  rw [hz]
  exact Finset.card_le_one.mp hc.le _ ((GD.root_mem h.ne).mpr hp) _ hw

/-- Recover a local value when all contributing roots are in a single
orbit. The origin need not be a root. -/
theorem Residue.AtIndex.recover (h : AtIndex P Q (r*m) N i 0)
    (hb : border P = f^r) (hf : f.Monic) (hd : f.natDegree = m)
    (hr : 0 < r) (hm : 0 < m) (hi : i < N)
    (hp : Cover.Character u v E P) (hq : Cover.Character u v F Q)
    (hv : 0 < v) (ha : a*u ≡ 1 [MOD v]) (he : E+i ≡ F+u [MOD v])
    (hz : z ≠ 0) (ho : f.rootMultiplicity z = k) (hk : 0 < k)
    (ho' : ∀ t : K, t^v = z^v → f.rootMultiplicity t = k)
    (hs : ∀ t : K, 0 < f.rootMultiplicity t → t^v ≠ z^v → ∀ w,
      Value (center t P) (center t Q) (r*f.rootMultiplicity t) N i w → w = 0) :
    Value (center z P) (center z Q) (r*k) N i 0 := by
  obtain ⟨w,hw,ht⟩ := h.root_sum (c := 1) (by simpa using hb) one_ne_zero hf hd hr hm hi
  let s := f.roots.toFinset.filter fun t => t^v = z^v
  have hmem : z ∈ s := Finset.mem_filter.mpr ⟨(GD.root_mem hf.ne_zero).mpr (by omega),rfl⟩
  have h₁ := ht z ((rootMultiplicity_pos hf.ne_zero).mp (by omega))
  rw [ho] at h₁
  have h₂ : ∑ t ∈ s, w t = 0 := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).trans hw
    intro t ht' hn
    have hl := (GD.root_mem hf.ne_zero).mp ht'
    exact hs t hl (fun e => hn (Finset.mem_filter.mpr ⟨ht',e⟩)) _
      (ht t ((rootMultiplicity_pos hf.ne_zero).mp hl))
  have h₃ : ∑ t ∈ s, w t = ∑ _t ∈ s, w z := by
    refine Finset.sum_congr rfl fun t ht' => ?_
    obtain ⟨ht',he'⟩ := Finset.mem_filter.mp ht'
    have h₄ := ht t ((mem_roots hf.ne_zero).mp (Multiset.mem_toFinset.mp ht'))
    rw [ho' t he'] at h₄
    exact (Cover.agree hp hq hv ha he (Nat.mul_pos hr hk) hi hz he' h₁ h₄).symm
  rw [h₃,Finset.sum_const,nsmul_eq_mul] at h₂
  have he : w z = 0 := (mul_eq_zero.mp h₂).resolve_left
    (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨z,hmem⟩).ne')
  rwa [he] at h₁

theorem Residue.AtIndex.recover_one (h : AtIndex P Q (r*m) N i 0)
    (hb : border P = f^r) (hf : f.Monic) (hd : f.natDegree = m)
    (hr : 0 < r) (hm : 0 < m) (hi : i < N)
    (hp : Cover.Character u v E P) (hq : Cover.Character u v F Q)
    (ha : a*u ≡ 1 [MOD v]) (he : E+i ≡ F+u [MOD v])
    (ho : Orbits f L v 0) (hl : Opposite.masses L = [k]) :
    ∃ z : K, z ≠ 0 ∧ f.rootMultiplicity z = k ∧
      Value (center z P) (center z Q) (r*k) N i 0 := by
  obtain ⟨z,hz,ht,hs⟩ := ho.one_class hl
  have hk := Opposite.masses_pos ho.ne (a := k) (by simp [hl])
  refine ⟨z,hz,ht,h.recover hb hf hd hr hm hi hp hq ho.pp ha he hz ht hk ?_ ?_⟩
  · intro t hh
    have hn : t ≠ 0 := by
      intro h₀
      rw [h₀,zero_pow ho.pp.ne'] at hh
      exact pow_ne_zero _ hz hh.symm
    rw [ho.order hn,hh,← ho.order hz,ht]
  intro t h₀ hn
  have ht : t ≠ 0 := by
    intro e
    rw [e,ho.order_zero] at h₀
    omega
  exact False.elim (hn (hs t ht h₀))

end J2
