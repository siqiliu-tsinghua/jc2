module

public import J2.PowerTrace.Site

/-! # Separate a single multiplicity class by finitely many polynomial tests -/

@[expose] public section
noncomputable section
namespace J2.RatioMoment
open Polynomial Residue MomentOrder Poles

variable {K : Type*} [Field K] {P Q : Plane K} {f : K[X]} {m i N k r w l : ℕ}

open scoped Classical

theorem separate_group [IsAlgClosed K] (hm : 0 < m) (hi : i < N)
    (hb : border P = f^r) (hf : f.Monic) (hd : (border P).natDegree = m)
    (hcard : (group f k).card ≤ l)
    (hc : ∀ t : K, 0 < f.rootMultiplicity t → ∀ q v,
      (f.rootMultiplicity t = k → w ≤ q) →
      Value (center t P) (y K^q*center t Q) (r*f.rootMultiplicity t) N i v → v = 0)
    (ht : ∀ j < l*w, AtIndex P (y K^j*Q) m N i 0) : Quiet P Q N i := by
  have hn := hf.ne_zero
  let μ (t : K) := if f.rootMultiplicity t = k then w else 0
  have hs (t : K) (ht : t ∈ (border P).roots.toFinset) : 0 < f.rootMultiplicity t := by
    rw [hb,GD.root_mem (pow_ne_zero _ hn),order_pow hn] at ht
    exact Nat.pos_of_mul_pos_left ht
  refine isolate hm hi (by rw [hb]; exact hf.pow _) hd (μ := μ) ?_ ?_ ht
  · have hsub : (border P).roots.toFinset ⊆ f.roots.toFinset :=
      fun t ht => (GD.root_mem hn).mpr (hs t ht)
    refine (Finset.sum_le_sum_of_subset hsub (f := μ)).trans ?_
    unfold μ
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hcard
  intro t ht q v hq hv
  rw [hb,order_pow hn] at hv
  exact hc t (hs t ht) q v (fun he => by simpa [μ,he] using hq) hv

theorem poly (hi : i < N) (hb : (border P).Monic)
    (hd : (border P).natDegree = m)
    (hw : ∀ j ≤ w, AtIndex P (y K^j*Q) m N i 0)
    (g : K[X]) (hg : g.natDegree ≤ w) : AtIndex P (vertical g*Q) m N i 0 := by
  have hv : Probe P (vertical g*Q) (border P) m N i 0 := by
    refine Probe.zero_poly (d := w+1) ?_ (by omega)
    intro j hj
    obtain ⟨B,R,ht,he⟩ := hw j (by omega)
    exact ⟨_,_,ht,ht.border_of_degree (by omega) hb hd one_ne_zero (by simp),he⟩
  obtain ⟨B,R,ht,_,he⟩ := hv
  exact ⟨_,_,ht,he⟩

end J2.RatioMoment
