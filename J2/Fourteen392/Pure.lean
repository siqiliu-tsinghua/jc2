module

public import J2.Fourteen392.Obstruction

/-! # Excluding twelve simple roots -/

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

theorem SimpleTrace.signals {v : K → K} [CharZero K] (h : SimpleTrace f J v) (hJ : J ≠ 0)
    (hf : f = sites f.roots.toFinset id) : Signals f.roots.toFinset id v (-J/12) := by
  refine ⟨div_ne_zero (neg_ne_zero.mpr hJ) (by norm_num),?_,by simpa using h.sum 0 (by decide),by simpa using h.sum 1 (by decide)⟩
  intro z hz
  have he := h.cube z hz
  rw [hf,show eval z (derivative (sites f.roots.toFinset id)) = _ from sites_derivative id hz] at he
  apply (eq_div_iff (by norm_num : (12:K) ≠ 0)).mpr
  linear_combination he

theorem Twelve.pure [CharZero K] [IsAlgClosed K] (h : Twelve P Q f J) (hf : Pure f) :
    False := by
  let : Fact (Nat.Prime 29) := ⟨by decide⟩
  obtain ⟨O,hO⟩ := Good.over_prime K (p := 29) (by decide)
  obtain ⟨S,x,r,t,c,hs,hn,hx,hg,hw⟩ := h.setup (fun z => (hf z).trans (by decide)) O
  obtain ⟨z,hz,hp⟩ := hg.positive hw
  obtain ⟨n,he⟩ := simple_shape hf h.monic h.degree
  obtain ⟨u,j,e,k,hu,hj,he',hk,h₁,h₂,hk',hi,hj',he''⟩ := simple_partition hf h.monic.ne_zero n (hg.dvd hz) hp
  obtain ⟨y,a,d,ha,hR⟩ := hg.resolve (z := z) (by rw [h₁,Finset.card_insert_of_notMem hj,Finset.card_insert_of_notMem he',hu]; decide)
  rw [h₁] at hR
  obtain ⟨v,hv⟩ := h.plain_trace hf
  have gs := (hv.signals h.jn he).affine (Y := O.subtype ∘ x) (p := r) hn
    (fun i hi => hx i (hs hi))
  have h₀ : k ∈ S := hs (by rw [h₂]; exact Finset.mem_insert_self ..)
  have hm := Moments.affine (h := id) (v := v) (S := f.roots.toFinset)
    (show Moments f.roots.toFinset id v from hv.sum) (Y := O.subtype ∘ x) (p := r) hn
    (fun i hi => hx i (hs hi))
  rw [h₂] at gs hm
  have hu' : u ⊆ insert j (insert e u) := (Finset.subset_insert e u).trans (Finset.subset_insert j _)
  obtain ⟨V,β,hβ,hv,hm⟩ := descend gs hm hk hu (fun i h => hR.scale i (hu' h))
    hR.ne hR.small (hR.distinct.mono hu')
    (fun h => hk' (mem_fibre.mpr ⟨h₀,h.symm.trans ha⟩))
  obtain ⟨κ,hκ,hs⟩ := hR.signed
  exact obstruction hu hj he' hi hj' he'' hR.distinct hκ hs hv hβ hm

theorem Twelve.four [CharZero K] [IsAlgClosed K] (h : Twelve P Q f J) :
    ∃ z : K, f.rootMultiplicity z = 4 := by
  by_contra! hn
  exact h.pure (fun z => (h.orders z).resolve_right (hn z))


end J2.Fourteen392
