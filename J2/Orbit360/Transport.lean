module

public import J2.Orbit360.PureFibre
public import J2.Orbit360.Wheel

/-! # Scaling the cubic amplitudes across a fibre of size eight -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Good

open ClockReduction IsLocalRing
open scoped Classical
variable {K ι : Type*} [Field K] {S T U : Finset ι} {O : ValuationSubring K}
    {x y : ι → O} {a b d c : O} {w : ι → ℤ} {u : ResidueField O}
    {i j : ι} {h : ι → K} {l m n : ℕ}


structure Signals (S : Finset ι) (h v : ι → K) (r : K) : Prop where
  ne : r ≠ 0
  cube : ∀ i ∈ S, v i^3*gap S h i ^4 = r
  first : (∑ i ∈ S, v i) = 0
  second : (∑ i ∈ S, h i*v i) = 0

variable {v : ι → K} {r p q : K}

theorem Signals.affine (g : Signals S h v r) {Y : ι → K} (hn : q ≠ 0)
    (he : ∀ i ∈ S, h i = p+q*Y i) :
    Signals S Y v (r / (q^(S.card-1))^4) := by
  refine ⟨div_ne_zero g.ne (by positivity),?_,g.first,?_⟩
  · intro i hi
    rw [eq_div_iff (by positivity),← g.cube i hi,gap_affine hi h Y p q he]
    ring
  apply mul_left_cancel₀ hn
  rw [mul_zero,Finset.mul_sum]
  trans (∑ i ∈ S, h i*v i) - p*(∑ i ∈ S, v i)
  · rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [he i hi]; ring
  rw [g.second,g.first,mul_zero,sub_zero]

theorem Signals.inner (g : Signals (insert j S) (O.subtype ∘ x) v r)
    (hj : j ∉ S) (hS : S.card = 7)
    (he : ∀ i ∈ S, x i = a+d*y i) (hd : d ≠ 0) (hd' : residue O d = 0)
    (hi : Set.InjOn (red y) S) (hf : residue O a ≠ red x j)
    (hq : q^3*r = (O.subtype d)^24) :
    ∃ (V : ι → ResidueField O) (β : ResidueField O), β ≠ 0 ∧
      (∀ i ∈ S, Red O (v i*q) (V i)) ∧
      (∀ i ∈ S, V i^3 * (gap S (red y) i)^4 = β) := by
  have hn : O.subtype d ≠ 0 := fun h => hd (O.subtype_injective (by rwa [map_zero]))
  have h₁ (i : ι) (hs : i ∈ S) :
      ∃ V, Red O (v i*q) V ∧ V^3 * (gap S (red y) i)^4 =
        1 / (residue O a-red x j)^4 := by
    have ht := g.cube i (Finset.mem_insert_of_mem hs)
    rw [gap_insert _ hj hs,← gap_map,gap_affine hs x y a d he,hS,map_mul,map_pow] at ht
    have h₀ : Red O (O.subtype (gap S y i) * (O.subtype (x i)-O.subtype (x j)))
        (gap S (red y) i * (residue O a-red x j)) := by
      refine ⟨gap S y i*(x i-x j),rfl,?_⟩
      rw [map_mul,map_sub,gap_map,he i hs,map_add,map_mul,hd',zero_mul,add_zero]
      rfl
    have hg := gap_ne hs hi
    have hh := pow_ne_zero 4 (mul_ne_zero hg (sub_ne_zero.mpr hf))
    have hr := (Red.one O).divide (h₀.pow 4) hh ((v i*q)^3) (by
      apply mul_left_cancel₀ (pow_ne_zero 24 hn)
      rw [mul_one]
      simp only [Function.comp_apply] at ht
      norm_num only [show 7-1 = 6 by decide] at ht
      linear_combination q^3*ht+hq)
    obtain ⟨V,hV,hv⟩ := hr.root (by decide)
    exact ⟨V,hV,by rw [hv]; field_simp⟩
  choose! V hV h₀ using h₁
  exact ⟨V,_,by exact div_ne_zero one_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hf)),hV,h₀⟩

theorem Signals.outer (g : Signals (insert j S) (O.subtype ∘ x) v r)
    (hj : j ∉ S) (he : ∀ i ∈ S, x i = a+d*y i)
    (hd : d ≠ 0) (hd' : residue O d = 0) (hf : residue O a ≠ red x j)
    (hq : q^3*r = (O.subtype d)^24) :
    Red O (v j*q/O.subtype d) 0 := by
  have hn : O.subtype d ≠ 0 := fun h => hd (O.subtype_injective (by rwa [map_zero]))
  have ht := g.cube j (Finset.mem_insert_self ..)
  have hg : Red O (gap (insert j S) (O.subtype ∘ x) j) (gap (insert j S) (red x) j) :=
    ⟨gap (insert j S) x j,gap_map O.subtype _ _ _,gap_map (residue O) _ _ _⟩
  have hu : gap (insert j S) (red x) j ≠ 0 := by
    rw [gap,Finset.erase_insert hj,Finset.prod_ne_zero_iff]
    intro i hi
    apply sub_ne_zero.mpr
    change residue O (x j) ≠ residue O (x i)
    rw [he i hi,map_add,map_mul,hd',zero_mul,add_zero]
    exact hf.symm
  have hh : Red O (O.subtype d ^ 21) 0 := ⟨d^21,map_pow O.subtype _ _,by simp [hd']⟩
  apply Red.small_of_power (n := 3) _ (by decide)
  apply hh.solve (hg.pow 4) (pow_ne_zero 4 hu) _ (mul_zero _)
  rw [div_pow,← mul_div_assoc,div_eq_iff (pow_ne_zero _ hn),mul_pow]
  linear_combination q^3*ht + hq

end J2.Orbit360
