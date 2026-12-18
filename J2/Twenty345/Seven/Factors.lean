module

public import J2.Twenty345.Seven.Split

/-! # The excess seven is a single seventh power in the residue field -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Seven
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B : Polynomial A} [CharP (ResidueField A) 7]
variable {F : Type*} [Field F] {w : ι → F}

theorem part_prod (s : Finset ι) (w : ι → F) (m : ι → ℕ) (k : ℕ) :
    part s w m k = ∏ z ∈ s.image w, (X-C z)^num (fibre s w z) m k := by
  have he (z : F) : (fibre s m k).filter (fun i => w i = z) = fibre (fibre s w z) m k := by
    ext i
    simp only [mem_fibre,Finset.mem_filter]
    tauto
  rw [part,sites,← Finset.prod_fiberwise_of_maps_to (s := fibre s m k)
    (t := s.image w) (g := w) (fun i hi => Finset.mem_image_of_mem w (mem_fibre.mp hi).1)]
  apply Finset.prod_congr rfl
  intro z _
  rw [he]
  exact sites_same _ _ z (by intro i hi;exact (mem_fibre.mp (mem_fibre.mp hi).1).2)

theorem power (h : Patch s x m u) (hs : Cluster s m) :
    ∃ z ∈ s.image (red x), num (fibre s (red x) z) m 1 + 7 = 2*num (fibre s (red x) z) m 0 ∧
      part s (red x) m 0 ^ 2 = part s (red x) m 1*(X-C z)^7 := by
  obtain ⟨z,hz,hz',hw⟩ := hs.locate h
  refine ⟨z,hz,hz',?_⟩
  rw [part_prod,part_prod,← Finset.prod_pow,← Finset.prod_erase_mul _ _ hz]
  conv_rhs => lhs; rw [← Finset.prod_erase_mul _ _ hz]
  rw [mul_assoc,← pow_add,← pow_mul,mul_comm _ 2,← hz']
  congr 1
  apply Finset.prod_congr rfl
  intro y hy
  rw [← pow_mul,mul_comm _ 2,hw y (Finset.mem_erase.mp hy).1]

omit [CharP (ResidueField A) 7] in
theorem isolated (h : Patch s x m u) (hu : u ∣ 7)
    (hi : i ∈ s) (hm : m i = 3) {j : ι} (hj : j ∈ s) (he : red x i = red x j) :
    i = j := by
  by_contra hn
  have hh := unit_gap h hu hi hm
  rw [gap,IsUnit.prod_iff] at hh
  have ht := hh j (Finset.mem_erase.mpr ⟨Ne.symm hn,hj⟩)
  rw [← residue_ne_zero_iff_isUnit,map_sub,sub_ne_zero] at ht
  exact ht he

theorem phase_gap {a : F} (hs : Small s m)
    (hp : part s w m 0 ^ 2 = part s w m 1*(X-C a)^7)
    (hi : i ∈ s) (hm : m i = 3) :
    phase s w m i*(w i-a)^7 = gap s w i ^ 2 := by
  have h₀ : (part s w m 3).eval (w i) = 0 := sites_eval _ (mem_fibre.mpr ⟨hi,hm⟩)
  have he := congrArg (eval (w i)) hp
  rw [eval_pow,eval_mul,eval_pow,eval_sub,eval_X,eval_C] at he
  rw [phase_triple hs.upper w hi hm,← sites_derivative w hi,(factored w hs.upper).1,
    part_empty _ hs.double,mul_one]
  simp only [derivative_mul,eval_add,eval_mul,h₀,zero_mul,add_zero,eval_one,one_pow,mul_one,mul_pow,he]
  ring

end J2.Twenty345.Seven
