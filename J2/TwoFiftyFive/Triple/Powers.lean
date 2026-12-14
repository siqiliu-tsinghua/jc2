module

public import J2.TwoFiftyFive.Triple.Counts

/-! # The seventh-power law in terms of weighted differences -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Triple
open Polynomial IsLocalRing ClockReduction

open scoped Classical

variable {ι K A : Type*} {s t : Finset ι} {i : ι} {m : ι → ℕ}

section
variable [CommRing A] {x y : ι → A}

def weightProduct (s : Finset ι) (x : ι → A) (r : ι → ℕ) (i : ι) :=
  ∏ j ∈ s.erase i, (x i - x j)^(r j)

abbrev phase (s : Finset ι) (x : ι → A) (m : ι → ℕ) (i : ι) :=
  weightProduct s x (exponent ∘ m) i

structure Powers (s : Finset ι) (x : ι → A) (m : ι → ℕ) (a b c : A) : Prop where
  ne : c ≠ 0
  eqn : ∀ i ∈ s, m i = 3 → (a+b*x i)^7*phase s x m i = c

theorem product_map {B : Type*} [CommRing B] (φ : A →+* B)
    (s : Finset ι) (x : ι → A) (r : ι → ℕ) (i : ι) :
    φ (weightProduct s x r i) = weightProduct s (φ ∘ x) r i := by
  simp [weightProduct,map_prod]

theorem product_outer (ht : t ⊆ s) (hi : i ∈ t) (x : ι → A) (r : ι → ℕ) :
    weightProduct s x r i =
      (∏ j ∈ s \ t, (x i-x j)^(r j)) * weightProduct t x r i := by
  have he : s.erase i \ t.erase i = s \ t := by
    ext j
    simp only [Finset.mem_sdiff,Finset.mem_erase]
    by_cases hj : j = i <;> simp [hj,hi]
  rw [weightProduct,weightProduct,← he,Finset.prod_sdiff (Finset.erase_subset_erase i ht)]

theorem product_affine (r : ι → ℕ) (a d : A)
    (he : ∀ j ∈ s, x j = a+d*y j) (hi : i ∈ s) :
    weightProduct s x r i = d^((∑ j ∈ s, r j)-r i)*weightProduct s y r i := by
  have ht : (∑ j ∈ s, r j)-r i = ∑ j ∈ s.erase i, r j := by
    rw [← Finset.sum_erase_add _ _ hi,Nat.add_sub_cancel]
  rw [ht,← Finset.prod_pow_eq_pow_sum,weightProduct,weightProduct,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  rw [he _ hi,he _ (Finset.mem_of_mem_erase hj),← mul_pow,add_sub_add_left_eq_sub,mul_sub]

theorem product_phase (s : Finset ι) (x : ι → A) (m : ι → ℕ) (i : ι) :
    weightProduct s x m i ^ 3 = gap (fibre s m 3) x i ^ 7 * phase s x m i := by
  have he : (fibre s m 3).erase i = (s.erase i).filter (fun j => m j = 3) := by
    ext j
    simp only [Finset.mem_erase,mem_fibre,Finset.mem_filter]
    tauto
  unfold phase weightProduct gap
  rw [he,Finset.prod_filter,← Finset.prod_pow,← Finset.prod_pow,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  simp only [Function.comp_apply,exponent]
  by_cases hj : m j = 3
  · rw [ite_eq_left hj,ite_eq_left hj,hj]
    ring
  rw [ite_eq_right hj,ite_eq_right hj,one_pow,one_mul,← pow_mul,Nat.mul_comm]

end

variable [Field K] {x y : ι → K} {a b c : K}

theorem Powers.affine (h : Powers s x m a b c) (u d : K) (hd : d ≠ 0)
    (he : ∀ i ∈ s, x i = u+d*y i) :
    ∃ c', Powers s y m (a+b*u) (b*d) c' := by
  let k := (∑ j ∈ s, exponent (m j))-2
  refine ⟨c/d^k,div_ne_zero h.ne (pow_ne_zero _ hd),fun i hi hm => ?_⟩
  have hx := h.eqn i hi hm
  rw [he _ hi,phase,product_affine _ _ _ he hi] at hx
  simp only [Function.comp_apply,hm,show exponent 3 = 2 from rfl] at hx
  rw [eq_div_iff (pow_ne_zero _ hd)]
  unfold k phase
  linear_combination hx

end J2.TwoFiftyFive.Triple
