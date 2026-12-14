module

public import J2.GD.Jet.Nodes
public import J2.Good.Valuation

/-! # Signed products of differences and the leading interpolation coefficient -/

@[expose] public section
noncomputable section
namespace J2.ClockReduction
open Polynomial

open scoped Classical

variable {R ι : Type*} [CommRing R] {s t : Finset ι} {x : ι → R} {i : ι}
    {w : ι → ℤ} {c : R} {V : Polynomial R}

/-- The indices are kept even when distinct integral points have the same residue. -/
def sites (s : Finset ι) (x : ι → R) : Polynomial R := ∏ i ∈ s, (X-C (x i))

def gap (s : Finset ι) (x : ι → R) (i : ι) : R := ∏ j ∈ s.erase i, (x i-x j)

def Signed (s : Finset ι) (x : ι → R) (w : ι → ℤ) (c : R) (V : Polynomial R) : Prop :=
  ∀ i ∈ s, (w i:R)*gap s x i = c*V.eval (x i)

theorem sites_monic (s : Finset ι) (x : ι → R) : (sites s x).Monic :=
  monic_prod_X_sub_C x s

theorem sites_degree [Nontrivial R] (s : Finset ι) (x : ι → R) :
    (sites s x).natDegree = s.card := by
  rw [sites,natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp

theorem sites_map {S : Type*} [CommRing S] (φ : R →+* S) (s : Finset ι) (x : ι → R) :
    (sites s x).map φ = sites s (φ ∘ x) := by simp [sites,Polynomial.map_prod]

theorem sites_split (x : ι → R) (hi : i ∈ s) :
    sites s x = (X-C (x i))*sites (s.erase i) x :=
  (Finset.mul_prod_erase s (fun j => X-C (x j)) hi).symm

theorem sites_eval (x : ι → R) (hi : i ∈ s) : (sites s x).eval (x i) = 0 := by
  rw [sites_split x hi]
  simp

theorem sites_gap (s : Finset ι) (x : ι → R) (i : ι) :
    (sites (s.erase i) x).eval (x i) = gap s x i := by
  simp [sites,gap,eval_prod]

theorem sites_derivative (x : ι → R) (hi : i ∈ s) :
    (derivative (sites s x)).eval (x i) = gap s x i := by
  rw [sites_split x hi,derivative_mul]
  simp [sites_gap]

theorem sites_sdiff (x : ι → R) (ht : t ⊆ s) :
    sites (s \ t) x*sites t x = sites s x :=
  Finset.prod_sdiff ht

theorem gap_subset (x : ι → R) (ht : t ⊆ s) (hi : i ∈ t) :
    gap s x i = gap t x i * (sites (s \ t) x).eval (x i) := by
  rw [← sites_derivative x (ht hi),← sites_sdiff x ht,derivative_mul]
  simp [sites_eval x hi,sites_derivative x hi,mul_comm]

theorem gap_map {S : Type*} [CommRing S] (φ : R →+* S) (s : Finset ι) (x : ι → R) (i : ι) :
    φ (gap s x i) = gap s (φ ∘ x) i := by simp [gap,map_prod]

theorem gap_affine (hi : i ∈ s) (x y : ι → R) (a d : R)
    (h : ∀ j ∈ s, x j = a+d*y j) : gap s x i = d^(s.card-1)*gap s y i := by
  rw [gap,gap,← Finset.card_erase_of_mem hi,← Finset.prod_const,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j hj => ?_)
  rw [h i hi,h j (Finset.mem_of_mem_erase hj)]
  ring

theorem Signed.map {S : Type*} [CommRing S] (h : Signed s x w c V) (φ : R →+* S) :
    Signed s (φ ∘ x) w (φ c) (V.map φ) := by
  intro i hi
  simpa only [map_mul,map_intCast,gap_map,eval_map_apply,Function.comp_apply] using
    congrArg φ (h i hi)

theorem sum_gap [IsDomain R] {v : ι → R}
    (h : ∀ i ∈ s, v i*gap s x i = c*V.eval (x i)) (hi : Set.InjOn x s)
    (hv : V.natDegree < s.card) : ∑ i ∈ s, v i = c*V.coeff (s.card-1) := by
  let g (i : ι) := C (v i) * sites (s.erase i) x
  have he : ∑ i ∈ s, g i = C c * V := by
    apply sub_eq_zero.mp
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun i : ↥s => x i)
      (fun i j h => Subtype.ext (hi i.property j.property h))
    · rintro ⟨i,hs⟩
      simp only [eval_sub,eval_finsetSum,eval_mul,eval_C]
      rw [Finset.sum_eq_single_of_mem i hs]
      · simp [g,sites_gap,h i hs]
      intro j _ hne
      simp [g,sites_eval x (Finset.mem_erase.mpr ⟨hne.symm,hs⟩)]
    rw [Fintype.card_coe]
    apply (natDegree_sub_le _ _).trans_lt
    refine max_lt ((natDegree_sum_le_of_forall_le _ _ (n := s.card-1) ?_).trans_lt (by omega))
      ((natDegree_C_mul_le _ _).trans_lt hv)
    intro i hs
    apply (natDegree_C_mul_le _ _).trans
    rw [sites_degree,Finset.card_erase_of_mem hs]
  rw [← coeff_C_mul,← he,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i hs
  have hh := (sites_monic (s.erase i) x).coeff_natDegree
  rw [sites_degree,Finset.card_erase_of_mem hs] at hh
  unfold g
  rw [coeff_C_mul,hh,mul_one]

theorem Signed.sum [IsDomain R] (h : Signed s x w c V) (hi : Set.InjOn x s)
    (hv : V.natDegree < s.card) :
    ((∑ i ∈ s, w i : ℤ) : R) = c*V.coeff (s.card-1) := by
  rw [Int.cast_sum]
  exact sum_gap h hi hv

end J2.ClockReduction
