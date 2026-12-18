module

public import J2.Small360.Kernel

/-! # All parents carry a triple with a common scaled cube -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial Poles Residue
open scoped Classical

open Cluster Opposite
variable {K : Type*} [Field K] {P Q R U V H W T : Plane K} {z J t u w : K} {f L g : K[X]}
    {D c B v a b k m n i j : ℕ}
variable {A l r : ℕ} {path : Sieve.Route}
variable [CharZero K] [IsAlgClosed K]
variable {U' V' H' : K → Plane K}
namespace Frame
variable (h : Frame P Q R f J D c B a v)
    (s : ∀ z ∈ f.roots.toFinset, ClusterAt P Q D c a v z (U' z) (V' z) (H' z))
include h s

theorem some_triple (hd : ∀ z ∈ f.roots.toFinset, ∀ y : K,
    (sectionPoly (H' z)).rootMultiplicity y ≤ 2) : False := by
  choose! w hw hn using fun z hz => (s z hz).doubles h hz (hd z hz)
  have hi := h.kernel (.inr ⟨rfl,rfl⟩) hw
  have hh := interp_nonzero hi h.zero_mem (hn 0 h.zero_mem rfl)
  rw [h.card] at hh
  omega

theorem triples : ∃ x : K, ∀ z ∈ f.roots.toFinset,
    ∃ t : K, (sectionPoly (H' z)).rootMultiplicity t = 3 ∧
      (amplitude (sectionPoly (H' z)) 3 t)^3 *
        ((derivative (nodes f.roots.toFinset)).eval z)^8 = x := by
  choose! w hw hd hh ht using fun z hz => (s z hz).triples h hz
  obtain ⟨y,hy,hY⟩ : ∃ y ∈ f.roots.toFinset, w y ≠ 0 := by
    by_contra! h₀
    exact h.some_triple s fun z hz => hd z hz (h₀ z hz)
  have hi := h.kernel (.inl ⟨rfl,rfl⟩) hw
  let M := interp f.roots.toFinset w 0
  have hm : M.natDegree = 0 := by
    have hd' := interp_nonzero hi hy hY
    rw [h.card] at hd'
    unfold M
    omega
  let μ := M.coeff 0
  have hμ (z : K) (hz : z ∈ f.roots.toFinset) :
      μ = w z*(derivative (nodes f.roots.toFinset)).eval z := by
    have he := interp_eval (w := w) hz
    change M.eval z = _ at he
    rw [eq_C_of_natDegree_eq_zero hm,eval_C] at he
    exact he
  have hmn : μ ≠ 0 := by rw [hμ y hy]; exact mul_ne_zero hY (nodes_simple hy)
  refine ⟨3*(2*J/(v:K))^2/(196*μ^7),?_⟩
  intro z hz
  have hn : w z ≠ 0 := fun he => hmn (by rw [hμ z hz,he,zero_mul])
  obtain ⟨t,h₀⟩ := hh z hz hn
  refine ⟨t,h₀,?_⟩
  rw [eq_div_iff (mul_ne_zero (by norm_num : (196:K) ≠ 0) (pow_ne_zero 7 hmn)),hμ z hz]
  have hc := ht z hz t h₀
  rw [h.scales hz] at hc
  linear_combination hc

end Frame

end J2.Small360
