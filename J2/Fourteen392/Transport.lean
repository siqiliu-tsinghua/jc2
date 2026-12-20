module

public import J2.Fourteen392.Fibre
public import J2.Orbit360.Transport

/-! # Five moments under affine change and reduction -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Good Orbit360

open ClockReduction IsLocalRing
open scoped Classical
variable {K ι : Type*} [Field K] {S T U : Finset ι} {O : ValuationSubring K}
    {x y : ι → O} {a b d c : O} {w : ι → ℤ} {u : ResidueField O}
    {i j : ι} {h : ι → K} {l m n : ℕ}


variable {P Q : Plane K} {f : K[X]} {J γ δ : K}
variable {s t : Finset K} {x' y' : K → O}

variable {v : ι → K} {r p q : K}

def Moments (S : Finset ι) (h v : ι → K) : Prop :=
  ∀ n ≤ 4, (∑ i ∈ S, h i^n*v i) = 0

theorem Moments.affine (g : Moments S h v) {Y : ι → K} (hn : q ≠ 0)
    (he : ∀ i ∈ S, h i = p+q*Y i) : Moments S Y v := by
  intro n hn'
  apply mul_left_cancel₀ (pow_ne_zero n hn)
  rw [mul_zero,Finset.mul_sum]
  trans ∑ i ∈ S, (h i + -p)^n*v i
  · exact Finset.sum_congr rfl fun i hi => by rw [he i hi,add_right_comm,add_neg_cancel,zero_add,
      mul_pow,mul_assoc]
  simp_rw [add_pow,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hh := g k (by have := Finset.mem_range.mp hk; omega)
  rw [← zero_mul ((-p)^(n-k)*(n.choose k:K)),← hh,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem inner (g : Signals (insert j S) (O.subtype ∘ x) v r)
    (hj : j ∉ S) (hS : S.card = 11)
    (he : ∀ i ∈ S, x i = a+d*y i) (hd : d ≠ 0) (hd' : residue O d = 0)
    (hi : Set.InjOn (red y) S) (hf : residue O a ≠ red x j)
    (hq : q^3*r = (O.subtype d)^40) :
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
      apply mul_left_cancel₀ (pow_ne_zero 40 hn)
      rw [mul_one]
      simp only [Function.comp_apply] at ht
      norm_num only [show 11-1 = 10 by decide] at ht
      linear_combination q^3*ht+hq)
    obtain ⟨V,hV,hv⟩ := hr.root (by decide)
    exact ⟨V,hV,by rw [hv]; field_simp⟩
  choose! V hV h₀ using h₁
  exact ⟨V,_,by exact div_ne_zero one_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hf)),hV,h₀⟩

theorem outer (g : Signals (insert j S) (O.subtype ∘ x) v r)
    (hj : j ∉ S) (he : ∀ i ∈ S, x i = a+d*y i)
    (hd : d ≠ 0) (hd' : residue O d = 0) (hf : residue O a ≠ red x j)
    (hq : q^3*r = (O.subtype d)^40) :
    Red O (v j*q/(O.subtype d)^4) 0 := by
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
  have hh : Red O (O.subtype d ^ 28) 0 := ⟨d^28,map_pow O.subtype _ _,by simp [hd']⟩
  apply Red.small_of_power (n := 3) _ (by decide)
  apply hh.solve (hg.pow 4) (pow_ne_zero 4 hu) _ (mul_zero _)
  rw [div_pow,← mul_div_assoc,div_eq_iff (pow_ne_zero _ (pow_ne_zero 4 hn)),mul_pow]
  linear_combination q^3*ht + hq



theorem descend [IsAlgClosed K]
    (g : Signals (insert j S) (O.subtype ∘ x) v r)
    (hm : Moments (insert j S) (O.subtype ∘ x) v)
    (hj : j ∉ S) (hS : S.card = 11)
    (he : ∀ i ∈ S, x i = a+d*y i) (hd : d ≠ 0) (hd' : residue O d = 0)
    (hi : Set.InjOn (red y) S) (hf : residue O a ≠ red x j) :
    ∃ (V : ι → ResidueField O) (β : ResidueField O),
      β ≠ 0 ∧ (∀ i ∈ S, V i^3*(gap S (red y) i)^4 = β) ∧ Moments S (red y) V := by
  obtain ⟨q,hq⟩ := IsAlgClosed.exists_pow_nat_eq ((O.subtype d)^40/r) (by decide : 0 < 3)
  rw [eq_div_iff g.ne] at hq
  have hn : O.subtype d ≠ 0 := fun h => hd (O.subtype_injective (by rwa [map_zero]))
  obtain ⟨V,β,hb,hV,hg⟩ := inner g hj hS he hd hd' hi hf hq
  have hz := outer g hj he hd hd' hf hq
  refine ⟨V,β,hb,hg,?_⟩
  intro n hn'
  let Y (i : ι) := (O.subtype (x i)-O.subtype a)/O.subtype d
  have hy (i : ι) (hs : i ∈ S) : Y i = O.subtype (y i) := by
    unfold Y
    rw [he i hs,map_add,map_mul,add_sub_cancel_left,mul_div_cancel_left₀ _ hn]
  have h₀ : Red O (Y j^n*(v j*q)) 0 := by
    have hu : Red O (O.subtype (x j)-O.subtype a) (red x j-residue O a) :=
      ⟨x j-a,rfl,map_sub ..⟩
    have ha : Red O (O.subtype d) 0 := ⟨d,rfl,hd'⟩
    have hh := ((hu.pow n).mul hz).mul (ha.pow (4-n))
    rw [mul_zero,zero_mul] at hh
    convert hh using 1
    unfold Y
    rw [div_pow,show (O.subtype d)^4 = (O.subtype d)^n*(O.subtype d)^(4-n) by
      rw [← pow_add,Nat.add_sub_of_le hn']]
    field_simp
  have h₁ (i : ι) (hs : i ∈ S) : Red O (Y i^n*(v i*q)) (red y i^n*V i) := by
    rw [hy i hs]
    exact ((show Red O (O.subtype (y i)) (red y i) from ⟨_,rfl,rfl⟩).pow n).mul (hV i hs)
  have hc := hm.affine (Y := Y) (p := O.subtype a) hn (by
    intro i _
    simp only [Y,Function.comp_apply,mul_div_cancel₀ _ hn,add_sub_cancel]) n hn'
  have hu := (h₀.add (sum_red h₁)).of_eq_zero (by
    simpa only [Finset.sum_insert hj,add_mul,mul_assoc,Finset.sum_mul,zero_mul] using congrArg (·*q) hc)
  rwa [zero_add] at hu

end J2.Fourteen392
