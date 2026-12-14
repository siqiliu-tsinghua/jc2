module

public import J2.Ninefold.Charge

/-! # The signed weights and their normalized first moment on the special fibre -/

@[expose] public section
noncomputable section
namespace J2.Ninefold
open Polynomial GD ClockReduction

open scoped Classical

variable {K ι : Type*} [Field K] {s : Finset ι} {m n : ι → ℕ} {o : ι}
    {f g : Polynomial K} {L : K}

def mass (s : Finset ι) (x : ι → K) (m : ι → ℕ) (z : K) :=
  ∑ i ∈ fibre s x z, m i

omit [Field K] in
theorem sum_mass (s : Finset ι) (x : ι → K) (m : ι → ℕ) :
    ∑ a ∈ s.image x, mass s x m a = ∑ i ∈ s, m i :=
  Finset.sum_fiberwise_of_maps_to (fun _ hi => Finset.mem_image_of_mem x hi) m

theorem factors_mass (s : Finset ι) (x : ι → K) (m : ι → ℕ) :
    factors s x m = factors (s.image x) id (mass s x m) := by
  unfold factors
  rw [← Finset.prod_fiberwise_of_maps_to (fun _ hi => Finset.mem_image_of_mem x hi)
    (fun i => (1-C (x i)*X)^m i)]
  refine Finset.prod_congr rfl (fun a _ => ?_)
  rw [mass,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl (fun i hi => by rw [(mem_fibre.mp hi).2]; rfl)

theorem weight_mass {x : ι → K} (ho : o ∈ s) (hz : x o = 0) (m n : ι → ℕ) (a : K) :
    (∑ i ∈ fibre s x a, weight m n o i) =
      weight (mass s x m) (mass s x n) 0 a := by
  simp only [weight,mass,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,Finset.sum_ite_eq',mem_fibre,ho,hz,true_and,Nat.cast_sum]
  rw [eq_comm (a := 0)]

structure Layout (s : Finset K) (m n : K → ℕ) : Prop where
  origin : 0 ∈ s
  first : (∑ i ∈ s, m i) = 9
  second : (∑ i ∈ s, n i) = 13
  divisible : ∀ i ∈ s, 11 ∣ weight m n 0 i
  nonzero : ∃ i ∈ s, weight m n 0 i ≠ 0
  moment : (∑ i ∈ s, ((weight m n 0 i / 11:ℤ):K)*i) = 0

variable {t : Finset K} {a b : K → ℕ}

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem mass_moment [CharP K 11]
    (h : Agree 22 (factors t id b ^ 2) (factors t id a ^ 3))
    (hd : ∀ i ∈ t, 11 ∣ weight a b 0 i) :
    (∑ i ∈ t, ((weight a b 0 i / 11:ℤ):K)*i) = 0 := by
  let u := fun i => 2*b i+if i = 0 then 1 else 0
  let v := fun i => 3*a i
  have hu : factors t id u = factors t id b ^ 2 := by
    have he : factors t id (fun i => if i = 0 then 1 else 0) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      by_cases hi : i = 0 <;> simp [hi]
    rw [show u = _ from rfl,factors_add,he,mul_one,factors_mul]
  have hv : factors t id v = factors t id a ^ 3 := factors_mul ..
  rw [← hu,← hv] at h
  have he (i : K) (hi : i ∈ t) :
      low u 11 i = low v 11 i ∧
      weight a b 0 i / 11 = (digit u 11 i:ℤ)-digit v 11 i := by
    specialize hd i hi
    simp only [weight,low,digit,u,v] at hd ⊢
    by_cases hh : i = 0 <;> simp only [hh,ite_false,ite_true] at hd ⊢ <;> omega
  have hs := second_digit (p := 11) h (fun i hi => (he i hi).1)
  refine Eq.trans ?_ hs
  apply Finset.sum_congr rfl
  intro i hi
  rw [(he i hi).2,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  rfl

open IsLocalRing Good

theorem Corner.layout [CharZero K] [IsAlgClosed K] (h : Corner f g L)
    (A : ValuationSubring K) [CharP (ResidueField A) 11] :
    ∃ (d : K) (F G : Polynomial A) (s : Finset (ResidueField A)) (m n : ResidueField A → ℕ),
      d ≠ 0 ∧ F.map A.subtype = dilate d f ∧ G.map A.subtype = dilate d g ∧
      Layout s m n ∧ F.map (residue A) = factors s id m ∧
      G.map (residue A) = factors s id n := by
  obtain ⟨d,s,m,n,y,c,hd,ho,hs,hm,hn,hf,hg,hy,hc,hi,hp,hw⟩ := h.integral A
  have hz : red y 0 = 0 := by simp [red,hy]
  have he := weight_mass ho hz m n
  have hv (z) (ha : z ∈ s.image (red y)) :
      11 ∣ weight (mass s (red y) m) (mass s (red y) n) 0 z := by
    rw [← he]
    exact hw.double_weight (p := 11) hi hs ha
  obtain ⟨z,hz',hw'⟩ := hw.double_nonzero (p := 11) hi hp hs hc
  rw [he] at hw'
  have h₁ (m : K → ℕ) : (factors s y m).map (residue A) =
      factors (s.image (red y)) id (mass s (red y) m) := by
    rw [factors_map]
    exact factors_mass s (red y) m
  refine ⟨d,_,_,_,_,_,hd,hf,hg,⟨Finset.mem_image.mpr ⟨0,ho,hz⟩,
    (sum_mass _ _ _).trans hm,(sum_mass _ _ _).trans hn,hv,⟨z,hz',hw'⟩,
    mass_moment ?_ hv⟩,h₁ m,h₁ n⟩
  have hh := (h.model hf hg).agree.map (residue A)
  rwa [Polynomial.map_pow,Polynomial.map_pow,h₁,h₁] at hh

end J2.Ninefold
