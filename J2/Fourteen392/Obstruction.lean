module

public import J2.Fourteen392.Central

/-! # Normalizing the two complementary points -/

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

local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
variable [CharP K 29] {v : ι → K} {α β κ r z : K} {e : ι}

theorem normalized (hS : S.card = 11) (hj : j ∉ insert e S) (he : e ∉ S)
    (hw : ∀ i ∈ S, w i = 3) (hj' : w j = -2) (he' : w e = -2)
    (hx : Set.InjOn h (insert j (insert e S) : Finset ι))
    (hc : κ ≠ 0) (hs : Signed (insert j (insert e S)) h w κ (C 1))
    (hv : ∀ i ∈ S, v i^3*(gap S h i)^4 = β) (hb : β ≠ 0) (hm : Moments S h v)
    (hj₁ : h j = 12) (he₁ : h e = -12) : False := by
  have hh : (12:K)^2 = -1 := by
    have ht := CharP.cast_eq_zero K 29
    norm_num at ht
    linear_combination 5*ht
  have hN := hs.numerator_eq hx (by simp)
  rw [numerator_insert h w hj,numerator_insert h w he,sites_insert h he,hj',he',hj₁,he₁,
    numerator_const (n := 3) h (fun i hi => by norm_num [hw i hi])] at hN
  norm_num only [Int.cast_neg,Int.cast_ofNat,Nat.cast_ofNat,map_neg,map_ofNat] at hN
  have hu : (12:K[X])^2 = -1 := by simpa only [map_pow,map_neg,map_one,map_ofNat] using congrArg Polynomial.C hh
  have hf := eleven_unique (sites_monic _ _) ((sites_degree _ _).trans hS) (κ := κ) (by
    simp only [SevenPairs.cross,map_add,derivative_pow,derivative_X,derivative_one,
      Nat.cast_ofNat,Nat.reduceSub,pow_one,map_ofNat]
    linear_combination hN + 3*derivative (sites S h)*hu)
  have hn : (3:K) ≠ 0 := by
    exact_mod_cast natCast_nonzero (K := K) (p := 29) (by decide : 0 < 3) (by decide)
  refine no_eleven (hx.mono ((Finset.subset_insert e S).trans (Finset.subset_insert j _)))
    hf hm (β := β*3^4/κ^4) (by positivity) ?_
  intro i hi
  have ht := hs i (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi))
  rw [hw i hi,gap_insert h hj (Finset.mem_insert_of_mem hi),gap_insert h he hi,
    hj₁,he₁,eval_C,mul_one] at ht
  norm_num only [Int.cast_ofNat] at ht
  have hp : κ = 3*gap S h i*(h i^2+1) := by
    linear_combination -ht-3*gap S h i*hh
  rw [div_mul_eq_mul_div,eq_div_iff (pow_ne_zero 4 hc),hp,← hv i hi]
  ring

theorem obstruction (hS : S.card = 11) (hj : j ∉ insert e S) (he : e ∉ S)
    (hw : ∀ i ∈ S, w i = 3) (hj' : w j = -2) (he' : w e = -2)
    (hx : Set.InjOn h (insert j (insert e S) : Finset ι))
    (hc : κ ≠ 0) (hs : Signed (insert j (insert e S)) h w κ (C 1))
    (hv : ∀ i ∈ S, v i^3*(gap S h i)^4 = β) (hb : β ≠ 0) (hm : Moments S h v) : False := by
  have ht : h j ≠ h e := by
    intro hn
    have := hx (Finset.mem_insert_self ..)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)) hn
    exact hj (this.symm ▸ Finset.mem_insert_self ..)
  have h₂ : (2:K) ≠ 0 := by
    exact_mod_cast natCast_nonzero (K := K) (p := 29) (by decide : 0 < 2) (by decide)
  have h₂₄ : (24:K) ≠ 0 := by
    exact_mod_cast natCast_nonzero (K := K) (p := 29) (by decide : 0 < 24) (by decide)
  let p := (h j+h e)/2
  let q := (h j-h e)/24
  have hq : q ≠ 0 := div_ne_zero (sub_ne_zero.mpr ht) h₂₄
  let Y (i : ι) := (h i-p)/q
  have hy (i : ι) : h i = p+q*Y i := by simp [Y,mul_div_cancel₀ _ hq]
  have hY : Set.InjOn Y (insert j (insert e S) : Finset ι) :=
    fun i hi l hl h' => hx hi hl ((hy i).trans (by rw [h',← hy l]))
  let t := insert j (insert e S)
  have hs' : Signed t Y w (κ/q^(t.card-1)) (C 1) := by
    intro i hi
    have h' := hs i hi
    rw [gap_affine hi h Y p q (fun i _ => hy i),eval_C,mul_one] at h'
    rw [eval_C,mul_one,eq_div_iff (pow_ne_zero _ hq),← h']
    ring
  apply normalized hS hj he hw hj' he' hY (div_ne_zero hc (pow_ne_zero _ hq)) hs'
    (β := β/(q^(S.card-1))^4) _ (by positivity) (hm.affine hq (fun i _ => hy i))
  · rw [show Y j = _ from rfl,div_eq_iff hq]
    unfold p q
    field_simp
    ring
  · rw [show Y e = _ from rfl,div_eq_iff hq]
    unfold p q
    field_simp
    ring
  intro i hi
  rw [eq_div_iff (by positivity),← hv i hi,gap_affine hi h Y p q (fun i _ => hy i)]
  ring


end J2.Fourteen392
