module

public import J2.Residue.ConjugatePair
public import J2.Residue.RootSum
public import J2.Residue.FirstIndex
public import J2.Poles.WeightValue
public import J2.Cluster.Normalized
import J2.Seven.Entry
import J2.Cover.Masses

/-! # A conjugate pair of sevenfold poles with six additional simple roots -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twins
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V W T : Plane K} {z w a b α J : K} {f L : K[X]}

theorem pair (ho : Orbits f L 2 0) (hl : Opposite.masses L = [7,1,1,1])
    (hd : f.natDegree = 20) :
    ∃ z : K, z ≠ 0 ∧ f.rootMultiplicity z = 7 ∧ f.rootMultiplicity (-z) = 7 ∧
      ∀ t, t ≠ z → t ≠ -z → f.rootMultiplicity t ≤ 1 := by
  classical
  obtain ⟨b,hb,h₇⟩ := (Opposite.masses_mem L).mp (show 7 ∈ Opposite.masses L by simp [hl])
  have hn : b ≠ 0 := by
    intro h; subst b
    exact ho.nz ((mem_roots ho.ne).mp (Multiset.mem_toFinset.mp hb))
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq b (by decide : 0 < 2)
  have hp : z ≠ 0 := by rintro rfl; simp at hz; exact hn hz.symm
  refine ⟨z,hp,by rw [ho.order hp,hz,h₇],by rw [ho.order (neg_ne_zero.mpr hp),neg_sq,hz,h₇],?_⟩
  intro t ht hu
  by_cases h : t = 0
  · rw [h,ho.order_zero]; decide
  rw [ho.order h]
  have he : t^2 ≠ b := by
    rw [← hz]
    exact fun hx => (sq_eq_sq_iff_eq_or_eq_neg.mp hx).elim ht hu
  have hm := Cover.two_orders ho.ne he
  have he' := ho.total
  by_contra! hx
  have hh := (Opposite.masses_mem L).mpr ⟨t^2,(GD.root_mem ho.ne).mpr (by omega),rfl⟩
  simp [hl] at hh
  omega

theorem conjugate (hw : AtIndex P (W*Q) 40 32 4 0) (hP : Cover.Character 1 2 0 P)
    (hQ : Cover.Character 1 2 1 (W*Q)) (hs : Source P Q 8 12 3)
    (hf : f.Monic) (hd : f.natDegree = 20) (ha : a ≠ 0) (hb : border P = C a*f^2)
    (hz : z ≠ 0) (hp : f.rootMultiplicity z = 7) (hn : f.rootMultiplicity (-z) = 7)
    (hl : ∀ t, t ≠ z → t ≠ -z → f.rootMultiplicity t ≤ 1) :
    Vanishes (center z P) (center z (W*Q)) 14 32 4 := by
  classical
  obtain ⟨u,hu,hv⟩ := hw.root_sum (r := 2) (m := 20) hb ha hf hd (by decide)
    (by decide) (by decide)
  have he : ∑ t ∈ ({-z,z} : Finset K), u t = 0 := by
    refine Eq.trans (Finset.sum_subset ?_ ?_) hu
    · intro t ht
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      apply (GD.root_mem hf.ne_zero).mpr
      rcases ht with rfl|rfl <;> omega
    intro t ht ht'
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ht'
    have ht₀ := (GD.root_mem hf.ne_zero).mp ht
    have ht₁ := hl t ht'.2 ht'.1
    obtain ⟨B,R,hr,hB,hR⟩ := hv _ ((rootMultiplicity_pos hf.ne_zero).mp ht₀)
    by_contra hx
    have := hr.power_weight (by omega) hB (by decide) (hR.trans_ne hx)
      ((hs.multiple W).centered t) (by omega)
    omega
  rw [Finset.sum_pair (neg_ne_self.mpr hz)] at he
  have hv₁ := hv z ((rootMultiplicity_pos hf.ne_zero).mp (by omega))
  have hv₂ := hv (-z) ((rootMultiplicity_pos hf.ne_zero).mp (by omega))
  rw [hp] at hv₁
  rw [hn] at hv₂
  have he' := Cover.agree hP hQ (by decide) (a := 1) (by decide) (by decide)
    (by decide) (by decide) hz (neg_sq z) hv₁ hv₂
  have h₀ : u z = 0 := by linear_combination (he + he')/2
  rwa [Vanishes,← h₀]

theorem impossible (hc : Chart (center z P) (center z Q) 2 3 4 3 7)
    (hw : Vanishes (center z P) (center z (W*Q)) 14 32 4) (hW : border W = X)
    (hf : f.Monic) (hd : f.natDegree = 20) (ha : a ≠ 0) (hb : border P = C a*f^2)
    (hz : z ≠ 0) (hp : f.rootMultiplicity z = 7) : False := by
  have hs : border (MvPolynomial.C a⁻¹*P) = f^2 := by
    rw [map_mul,border_C,hb,← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul]
  obtain ⟨B,R,h,_⟩ := prepared (by rw [hs]; exact hf.pow 2)
    (m := 40) (by rw [hs,natDegree_pow,hd]) (by decide) (by decide : 0 < 32) Q
  have hu : AtIndex (MvPolynomial.C a⁻¹*P) Q 40 32 4 (entry R 4 39) := ⟨_,_,h,rfl⟩
  have ht := hu.scale ha 1
  rw [← mul_assoc,← map_mul,mul_inv_cancel₀ ha,map_one,one_mul,one_mul] at ht
  obtain ⟨u,_,hv⟩ := ht.root_sum (r := 2) (m := 20) hb ha hf hd (by decide)
    (by decide) (by decide)
  have hv' := hv z ((rootMultiplicity_pos hf.ne_zero).mp (by omega))
  rw [hp] at hv'
  have he := hc.weight_value (a := 1) (b := 2) (by decide +kernel) (by decide)
    rfl rfl (by decide) hv' hw
  rw [hW,eval_X] at he
  rw [(mul_eq_zero.mp he.symm).resolve_left hz] at hv'
  exact Seven.no_vanish_chart hc hv'

end J2.ThreeEightyFour.Twins
