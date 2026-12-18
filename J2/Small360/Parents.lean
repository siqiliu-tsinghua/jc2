module

public import J2.Small360.Frame

/-! # A full set of fivefold parents and simultaneous choices of splits -/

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
namespace Frame
variable (h : Frame P Q R f J D c B a v)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem order (hz : z ∈ f.roots.toFinset) : f.rootMultiplicity z = 5 :=
  h.orders z ((GD.root_mem h.data.monic.ne_zero).mp hz)

omit [CharZero K] [IsAlgClosed K] in
theorem zero_mem : (0:K) ∈ f.roots.toFinset :=
  (GD.root_mem h.data.monic.ne_zero).mpr (by rw [h.base]; decide)

omit [CharZero K] in
theorem card : f.roots.toFinset.card = v+1 := by
  have hh := GD.degree_sum f
  rw [Finset.sum_congr rfl (g := fun _ => 5) (fun _ hz => h.order hz),Finset.sum_const,
    smul_eq_mul,h.data.degree,h.setup.level] at hh
  omega

omit [CharZero K] in
theorem power : f = nodes f.roots.toFinset^5 := by
  have hh : group f 5 = f.roots.toFinset := Finset.filter_true_of_mem (fun _ => h.order)
  obtain ⟨M,hm,hf,_⟩ := group_factor h.data.monic (by decide : 0 < 5)
  rw [hh] at hf
  have hd := h.data.degree
  rw [hf,((nodes_monic _).pow _).natDegree_mul hm,natDegree_pow,nodes_degree,
    h.card,h.setup.level] at hd
  have hd' : M.natDegree = 0 := by omega
  have h₁ : M = 1 := by rw [eq_C_of_natDegree_eq_zero hd',← hd',hm.coeff_natDegree,map_one]
  rwa [h₁,mul_one] at hf

omit [CharZero K] in
theorem scales (hz : z ∈ f.roots.toFinset) :
    amplitude f 5 z = ((derivative (nodes f.roots.toFinset)).eval z)^5 := by
  rw [nodes_amplitude hz (show f = nodes f.roots.toFinset^5 * 1 by rw [mul_one];exact h.power),
    eval_one,mul_one]

theorem at_root (hz : z ∈ f.roots.toFinset) :
    ∃ U V H, ClusterAt P Q D c a v z U V H :=
  clusters h.setup h.origin (h.data.toFace.chart (h.order hz) h.setup.heavy)

theorem family : ∃ U V H : K → Plane K, ∀ z ∈ f.roots.toFinset,
    ClusterAt P Q D c a v z (U z) (V z) (H z) := by
  choose! U V H ht using fun z : K => h.at_root (z := z)
  exact ⟨U,V,H,ht⟩

end Frame

end J2.Small360
