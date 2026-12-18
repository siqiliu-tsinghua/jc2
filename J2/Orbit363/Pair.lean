module

public import J2.Orbit363.Collect

/-! # Combining the quintuple and double residues -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]} {α β γ δ c₀ z₁ : K} {S W : Plane K}


variable {u Λ μ ν ω θ σ ξ : K} {L₀ D₀ Z Y : K[X]}
variable {h h' : ℤ}
variable [CharZero K] [IsAlgClosed K]
open scoped Classical

theorem orbit_sum (hz : z ≠ 0) (g : K → K) (hg : ∀ t, t^4 = z^4 → g t = g z) :
    ∑ t ∈ (X^4-C (z^4)).roots.toFinset, g t = 4*g z := by
  rw [Finset.sum_congr rfl (g := fun _ => g z) (by
    intro t ht
    rw [Multiset.mem_toFinset,mem_roots (X_pow_sub_C_ne_zero (by decide) _),
      IsRoot,eval_sub,eval_X_pow,eval_C,sub_eq_zero] at ht
    exact hg _ ht),Finset.sum_const,fiber_card (by decide) (pow_ne_zero _ hz),nsmul_eq_mul]
  norm_num

theorem Mixed.sums (e : Mixed f A z t u) (g : K → K)
    (h₀ : (∑ s ∈ f.roots.toFinset, g s) = 0)
    (h₁ : ∀ s, s^4 = z^4 → g s = g z)
    (h₂ : ∀ s, s^4 = t^4 → g s = g t)
    (h₃ : ∀ s, f.rootMultiplicity s = 1 → g s = 0) : g z + g t = 0 := by
  let orbit := fun x : K => (X^4-C (x^4)).roots.toFinset
  have hmem (x s : K) : s ∈ orbit x ↔ s^4 = x^4 := by
    unfold orbit
    rw [Multiset.mem_toFinset,
      mem_roots (X_pow_sub_C_ne_zero (by decide) _),IsRoot,eval_sub,eval_X_pow,eval_C,
      sub_eq_zero]
  have hd : Disjoint (orbit z) (orbit t) := Finset.disjoint_left.mpr fun _ h h' =>
    e.tx (((hmem _ _).mp h').symm.trans ((hmem _ _).mp h))
  have hh : (∑ s ∈ orbit z ∪ orbit t, g s) = 0 := by
    rw [← h₀]
    apply Finset.sum_subset
    · intro s hs
      rw [GD.root_mem e.orbit.full_ne]
      rcases Finset.mem_union.mp hs with h|h
      · rw [e.order ((hmem _ _).mp h)]; decide
      rw [e.order₂ ((hmem _ _).mp h)]; decide
    intro s hs h
    rw [Finset.mem_union,hmem,hmem,not_or] at h
    have := e.light h.1 h.2
    have := (GD.root_mem e.orbit.full_ne).mp hs
    exact h₃ _ (by omega)
  rw [Finset.sum_union hd,show (∑ s ∈ orbit z, g s) = 4*g z from orbit_sum e.nz g h₁,
    show (∑ s ∈ orbit t, g s) = 4*g t from orbit_sum e.tn g h₂] at hh
  linear_combination hh/4

namespace Sheet
variable (g : Sheet P Q R f J)
include g

theorem pair (e : Mixed f A z t u) (hs : Tests P Q b α β) (a : K) :
    ∃ v w : K,
      Value (center z P) (center z (second b α β a z*Q)) 10 1024 16 v ∧
      Value (center t P) (center t Q) 4 1024 16 w ∧
      v+t^2*(t^4-z^4)^2*w = 0 := by
  let G := second b α β a z
  have hfit : Fit b α β G 3 2 := second_fit
  have hq := (hfit.grid.mul g.gridQ).character (by decide) (u := 3) (by decide)
    (E := 35) (by decide)
  have hp := g.gridP.character (by decide) (u := 3) (by decide) (E := 22) (by decide)
  have ht : AtIndex P (G*Q) (2*33) 1024 16 0 := (hfit.use_test hs (by decide)).atIndex
  obtain ⟨m,hm,hv⟩ := ht.root_sum (c := 1) (by rw [map_one,one_mul,g.first])
    one_ne_zero g.monic g.degree (by decide) (by decide) (by decide)
  have hh (x : K) (k : ℕ) (hk : 0 < k) (he : f.rootMultiplicity x = k) :
      Value (center x P) (center x (G*Q)) (2*k) 1024 16 (m x) := by
    have h := hv x ((rootMultiplicity_pos g.monic.ne_zero).mp (he.symm ▸ hk))
    rwa [he] at h
  have hz := hh z 5 (by decide) (e.order rfl)
  have hy := hh t 2 (by decide) (e.order₂ rfl)
  have hv' := e.sums m hm
    (fun x hx => Cover.agree hp hq (by decide) (a := 3) (by decide)
      (by decide) (by decide) (by decide) e.nz hx hz (hh x _ (by decide) (e.order hx)) |>.symm)
    (fun x hx => Cover.agree hp hq (by decide) (a := 3) (by decide)
      (by decide) (by decide) (by decide) e.tn hx hy (hh x _ (by decide) (e.order₂ hx)) |>.symm)
    (fun x hx => g.simple (by decide : 16 ≤ 18) x G _ (hh x 1 (by decide) hx))
  obtain ⟨w,hw⟩ := g.value (e.order₂ rfl)
  have he := (g.toData.toFace.chart (e.order₂ rfl) (by decide)).weight_value
    (by decide +kernel) (a := 16) (b := 3) (by decide) rfl rfl (by decide) hw hy
  refine ⟨_,_,hz,hw,?_⟩
  rw [show (border G).eval t = t^2*(t^4-z^4)^2 by
    simp [G,second,line]; ring] at he
  rwa [← he]

end Sheet

end J2.Orbit363
