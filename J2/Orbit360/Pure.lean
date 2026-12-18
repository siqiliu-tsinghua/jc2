module

public import J2.Orbit360.Transport

/-! # Excluding the eight simple roots -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Good

open ClockReduction IsLocalRing
open scoped Classical
variable {K ι : Type*} [Field K] {S T U : Finset ι} {O : ValuationSubring K}
    {x y : ι → O} {a b d c : O} {w : ι → ℤ} {u : ResidueField O}
    {i j : ι} {h : ι → K} {l m n : ℕ}


variable {v : ι → K} {r : K}

theorem Signals.descend [IsAlgClosed K]
    (g : Signals (insert j S) (O.subtype ∘ x) v r)
    (hj : j ∉ S) (hS : S.card = 7)
    (he : ∀ i ∈ S, x i = a+d*y i) (hd : d ≠ 0) (hd' : residue O d = 0)
    (hi : Set.InjOn (red y) S) (hf : residue O a ≠ red x j) :
    ∃ (V : ι → ResidueField O) (β : ResidueField O),
      Signals S (red y) V β := by
  obtain ⟨q,hq⟩ := IsAlgClosed.exists_pow_nat_eq ((O.subtype d)^24/r) (by decide : 0 < 3)
  rw [eq_div_iff g.ne] at hq
  have hn : O.subtype d ≠ 0 := fun h => hd (O.subtype_injective (by rwa [map_zero]))
  obtain ⟨V,β,hb,hV,hg⟩ := g.inner hj hS he hd hd' hi hf hq
  have hz := g.outer hj he hd hd' hf hq
  refine ⟨V,β,hb,hg,?_,?_⟩
  · have h₀ : Red O (v j*q) 0 := by
      have ha : Red O (O.subtype d) 0 := ⟨d,rfl,hd'⟩
      simpa only [div_mul_cancel₀ _ hn,mul_zero] using hz.mul ha
    have hu := (h₀.add (sum_red hV)).of_eq_zero (by
      rw [← Finset.sum_mul,← add_mul,← Finset.sum_insert hj,g.first,zero_mul])
    rwa [zero_add] at hu
  let Y (i : ι) := (O.subtype (x i)-O.subtype a)/O.subtype d
  have hy (i : ι) (hs : i ∈ S) : Y i = O.subtype (y i) := by
    unfold Y
    rw [he i hs,map_add,map_mul,add_sub_cancel_left,mul_div_cancel_left₀ _ hn]
  have h₀ : Red O (Y j*(v j*q)) 0 := by
    have hu : Red O (O.subtype (x j)-O.subtype a) (red x j-residue O a) :=
      ⟨x j-a,rfl,map_sub ..⟩
    have hh := hu.mul hz
    rwa [mul_zero,← mul_div_assoc,← div_mul_eq_mul_div] at hh
  have h₁ (i : ι) (hs : i ∈ S) : Red O (Y i*(v i*q)) (red y i*V i) := by
    rw [hy i hs]
    exact (show Red O (O.subtype (y i)) (red y i) from ⟨_,rfl,rfl⟩).mul (hV i hs)
  have hc := (g.affine (Y := Y) (p := O.subtype a) hn (by
    intro i _
    simp only [Y,Function.comp_apply,mul_div_cancel₀ _ hn,add_sub_cancel])).second
  have hu := (h₀.add (sum_red h₁)).of_eq_zero (by
    simpa only [Finset.sum_insert hj,add_mul,mul_assoc,Finset.sum_mul,zero_mul] using congrArg (·*q) hc)
  rwa [zero_add] at hu

variable {P Q : Plane K} {f : K[X]} {J γ δ : K}
variable {s t : Finset K} {X₀ Y₀ : K → O}

theorem SimpleTrace.signals {v : K → K} [CharZero K] (h : SimpleTrace f J v) (hJ : J ≠ 0)
    (hf : f = sites f.roots.toFinset id) : Signals f.roots.toFinset id v (-J/12) := by
  refine ⟨div_ne_zero (neg_ne_zero.mpr hJ) (by norm_num),?_,by simpa using h.sum 0 (by decide),by simpa using h.sum 1 (by decide)⟩
  intro z hz
  have he := h.cube z hz
  rw [hf,show eval z (derivative (sites f.roots.toFinset id)) = _ from sites_derivative id hz] at he
  apply (eq_div_iff (by norm_num : (12:K) ≠ 0)).mpr
  linear_combination he

theorem Octic.pure [CharZero K] [IsAlgClosed K] (h : Octic P Q f J γ δ) (hf : Pure f) :
    False := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  obtain ⟨O,hO⟩ := Good.over_prime K (p := 19) (by decide)
  obtain ⟨S,x,r,t,c,hs,hn,hx,hg,hw⟩ := h.setup (fun z => (hf z).trans (by decide)) O
  obtain ⟨z,hz,hp⟩ := hg.positive hw
  obtain ⟨n,he⟩ := hf.shape h.monic h.degree
  obtain ⟨u,j,k,hu,hj,hk,h₁,h₂,hk',hi,hj'⟩ := hf.partition h.monic.ne_zero n (hg.dvd hz) hp
  obtain ⟨y,a,d,ha,hR⟩ := hg.resolve (z := z) (by rw [h₁,Finset.card_insert_of_notMem hj,hu]; decide)
  rw [h₁] at hR
  obtain ⟨v,hv⟩ := h.plain_trace hf
  have gs := (hv.signals h.jn he).affine (Y := O.subtype ∘ x) (p := r) hn
    (fun i hi => hx i (hs hi))
  have h₀ : k ∈ S := hs (by rw [h₂]; exact Finset.mem_insert_self ..)
  rw [h₂] at gs
  obtain ⟨V,β,hβ⟩ := gs.descend hk hu (fun i h => hR.scale i (Finset.mem_insert_of_mem h))
    hR.ne hR.small (hR.distinct.mono (Finset.subset_insert j u))
    (fun h => hk' (mem_fibre.mpr ⟨h₀,h.symm.trans ha⟩))
  obtain ⟨κ,hκ,hs⟩ := hR.signed
  exact wheel_obstruction hu hj hi hj' hR.distinct hκ hs hβ.cube hβ.ne hβ.first hβ.second

end J2.Orbit360
