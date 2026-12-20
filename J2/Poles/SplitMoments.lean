module

public import J2.Poles.GroupMoments
public import J2.MomentOrder.Group

/-! # Isolating a multiplicity class on a column with arbitrary leading coefficient -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} {f : K[X]} {α : K} {D c B a b k i r s N l : ℕ}

theorem split_moments
    (hp : border P = C α*f^r) (hα : α ≠ 0) (hf : f.Monic) (hB : f.natDegree = B)
    (hr : 0 < r) (hb : 0 < B) (hk : 0 < k) (hn : i < N) (hl : 0 < l)
    (h : ∀ z, f.rootMultiplicity z = k → Chart (center z P) (center z Q) r s D c k)
    (hs : Sieve.children r s D c k (Sieve.survives r s k) = false)
    (hc : a.Coprime b) (he : b*((r+s)*D-c) = a*((r+s)*k-1))
    (hi : b*i+a*(r*k-1) = a*(s*k)) (ht : a*(r*k)+(a*(s*k)+1) ≤ b*N)
    (hw : ∀ j < l, AtIndex P (y K^j*Q) (r*B) N i 0)
    (hz : ∀ z : K, 0 < f.rootMultiplicity z → f.rootMultiplicity z ≠ k →
      ∀ (G : Plane K) (v : K),
      Value (center z P) (center z (G*Q)) (r*f.rootMultiplicity z) N i v → v = 0) :
    ∃ w : K → K, InitialMoments (group f k) w l ∧
      ∀ z ∈ group f k, Value (center z P) (center z Q) (r*k) N i (w z) := by
  have hv := hw 0 hl
  rw [pow_zero,one_mul] at hv
  obtain ⟨w,_,hw'⟩ := hv.root_sum hp hα hf hB hr hb hn
  have hh (z : K) (hx : z ∈ group f k) :
      Value (center z P) (center z Q) (r*k) N i (w z) := by
    have ho := (mem_group hk).mp hx
    simpa only [ho] using hw' z ((rootMultiplicity_pos hf.ne_zero).mp (by omega))
  refine ⟨w,?_,hh⟩
  intro j hj
  obtain ⟨u,hu,h₂⟩ := (hw j hj).root_sum hp hα hf hB hr hb hn
  rw [← hu]
  refine (Finset.sum_congr rfl (g := u) ?_).trans
    (Finset.sum_subset (Finset.filter_subset _ _) ?_)
  · intro z hx
    have ho := (mem_group hk).mp hx
    have hv' := h₂ z ((rootMultiplicity_pos hf.ne_zero).mp (by omega))
    rw [ho] at hv'
    have hval := (h z ho).weight_value hs hc he hi ht (hh z hx) hv'
    simpa using hval.symm
  intro z hx hne
  have ho := (GD.root_mem hf.ne_zero).mp hx
  exact hz z ho (mt (mem_group hk).mpr hne) _ _
    (h₂ z ((rootMultiplicity_pos hf.ne_zero).mp ho))

end J2.Poles
