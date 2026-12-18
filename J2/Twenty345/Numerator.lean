module

public import J2.Twenty345.Patch
public import J2.Good.Primitive

/-! # Primitive numerators and the seventh powers at any scale -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B H : Polynomial A} {c : A}

/-- The translated numerator may lose degree after taking residue coefficients. -/
theorem content_factor (hb : B ≠ 0) :
    ∃ r : A, ∃ E : Polynomial A, r ≠ 0 ∧ E.map (residue A) ≠ 0 ∧ B = C r * E := by
  let val := fun j => A.valuation (A.subtype (B.coeff j))
  obtain ⟨j,hj,he⟩ := B.support.exists_max_image val (support_nonempty.mpr hb)
  have hn := mem_support_iff.mp hj
  have hd : C (B.coeff j) ∣ B := by
    apply (C_dvd_iff_dvd_coeff ..).mpr
    intro k
    by_cases hk : k ∈ B.support
    · obtain ⟨r,hr⟩ := (A.valuation_le_iff ..).mp (he k hk)
      exact ⟨r,A.subtype_injective (by rw [map_mul,mul_comm]; exact hr.symm)⟩
    rw [notMem_support_iff.mp hk]
    exact dvd_zero _
  obtain ⟨E,hE⟩ := hd
  refine ⟨_,E,hn,?_,hE⟩
  have hi : E.coeff j = 1 := by
    have hg := congrArg (fun f : Polynomial A => f.coeff j) hE
    rw [coeff_C_mul] at hg
    exact mul_left_cancel₀ hn (hg.symm.trans (mul_one _).symm)
  intro hz
  have := congrArg (fun f : Polynomial (ResidueField A) => f.coeff j) hz
  rw [coeff_map,hi,map_one,coeff_zero] at this
  exact one_ne_zero this

/-- The polynomial H collects precisely the factors outside this cluster. -/
structure Law (s : Finset ι) (x : ι → A) (m : ι → ℕ) (B : Polynomial A) : Prop where
  primitive : B.map (residue A) ≠ 0
  values : ∃ H : Polynomial A, ∃ c : A, ConstantUnit H ∧ c ≠ 0 ∧
    ∀ i ∈ s, m i = 3 → B.eval (x i)^7 * phase s x m i * H.eval (x i) = c

theorem Law.nonzero (h : Law s x m B) (hi : i ∈ s) (hm : m i = 3) : B.eval (x i) ≠ 0 := by
  obtain ⟨H,c,_,hc,he⟩ := h.values
  intro hz
  have hh := he i hi hm
  rw [hz,zero_pow (by decide : 7 ≠ 0),zero_mul,zero_mul] at hh
  exact hc hh.symm

theorem Law.associated (h : Law s x m B) {j : ι} (hi : i ∈ s) (hm : m i = 3)
    (hj : j ∈ s) (hn : m j = 3) :
    Associated (B.eval (x i)^7 * phase s x m i) (B.eval (x j)^7 * phase s x m j) := by
  obtain ⟨H,c,hH,_,he⟩ := h.values
  have h' := associated_mul_unit_right (B.eval (x i)^7 * phase s x m i) _ (hH.unit (x i))
  rw [he i hi hm,← he j hj hn] at h'
  exact h'.trans (associated_mul_unit_right _ _ (hH.unit (x j))).symm

theorem Column.adapted [IsAlgClosed K] {S : Finset K} {M : K → ℕ}
    {f P : K[X]} {u₀ c₀ : K} (h : Column f S M u₀ c₀ P) (A : ValuationSubring K) :
    ∃ (x : K → A) (u : A) (B : Polynomial A),
      Patch S x M u ∧ Law S x M B ∧ B.natDegree = P.natDegree ∧
      ∃ a d r : K, d ≠ 0 ∧ r ≠ 0 ∧ (∀ j ∈ S, j = a+d*A.subtype (x j)) ∧
        B.map A.subtype = C r*P.comp (C a+C d*X) := by
  obtain ⟨x,a,d,u,hd,he,hu,hi,hs,hs'⟩ := h.signed.normalize h.source A
    (by rw [h.count]; decide) (h.signed.injective h.source one_ne_zero)
  obtain ⟨i,hi'⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) h.triple)
  obtain ⟨hi',hm⟩ := mem_fibre.mp hi'
  let T := P.comp (C a+C d*X)
  have ht (j : K) (hj : j ∈ S) : T.eval (A.subtype (x j)) = P.eval j := by
    simp only [T,eval_comp,eval_add,eval_mul,eval_X,eval_C,← he j hj,id_eq]
  have hn : T ≠ 0 := by
    intro hz
    have hh := h.powers i hi' hm
    rw [← ht i hi',hz,eval_zero,zero_pow (by decide : 7 ≠ 0),zero_mul] at hh
    exact h.constant hh.symm
  obtain ⟨r,_,hr,⟨B,hB,rfl⟩,hb⟩ := Good.RedPoly.primitive A hn
  have hv (j : K) (hj : j ∈ S) (hj' : M j = 3) :
      A.subtype (B.eval (x j)^7 * phase S x M j) * d^size S M = r^7 * c₀ := by
    rw [map_mul,map_pow,← eval_map_apply,hB,eval_mul,eval_C,ht j hj,mul_pow,phase,
      product_map,← h.powers j hj hj',phase,product_affine (y := A.subtype ∘ x) _ a d he hj]
    simp only [Function.comp_apply,hj',show exponent 3 = 2 from rfl,size]
    ring
  refine ⟨x,u,B,⟨h.upper,hi,hs,hu,1,constant_one _,by rwa [← map_one C]⟩,
    ⟨hb,1,B.eval (x i)^7 * phase S x M i,constant_one _,?_,?_⟩,?_,a,d,r,hd,hr,he,hB⟩
  · intro hz
    have hh := hv i hi' hm
    rw [hz,map_zero,zero_mul] at hh
    exact mul_ne_zero (pow_ne_zero _ hr) h.constant hh.symm
  · intro j hj hj'
    rw [eval_one,mul_one]
    exact A.subtype_injective (mul_right_cancel₀ (pow_ne_zero _ hd)
      ((hv j hj hj').trans (hv i hi' hm).symm))
  rw [← natDegree_map_eq_of_injective A.subtype_injective,hB,natDegree_C_mul hr]
  unfold T
  rw [natDegree_comp,natDegree_add_eq_right_of_natDegree_lt (by
    rw [natDegree_C_mul_X _ hd,natDegree_C]; decide),natDegree_C_mul_X _ hd,mul_one]

theorem Column.patch [IsAlgClosed K] {S : Finset K} {M : K → ℕ}
    {f P : K[X]} {u₀ c₀ : K} (h : Column f S M u₀ c₀ P) (A : ValuationSubring K) :
    ∃ (x : K → A) (u : A) (B : Polynomial A),
      Patch S x M u ∧ Law S x M B ∧ B.natDegree = P.natDegree := by
  obtain ⟨x,u,B,hx,hl,he,_⟩ := h.adapted A
  exact ⟨x,u,B,hx,hl,he⟩

end J2.Twenty345
