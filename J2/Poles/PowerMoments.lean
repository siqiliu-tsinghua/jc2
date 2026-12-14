module

public import J2.Poles.Interpolate

/-! # Converting a local power law into polynomial identities on the root group -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial

open scoped Classical

variable {K : Type*} [Field K] {f M : Polynomial K} {k p l e : ℕ}

/-- The local power law has the same nonzero right hand side at every root
of a given multiplicity. -/
def PowerMoments (f : Polynomial K) (k p l : ℕ) : Prop :=
  ∃ (c : K) (w : K → K), c ≠ 0 ∧ InitialMoments (group f k) w l ∧
    ∀ z ∈ group f k, (w z)^p * (amplitude f k z)^k = c

theorem PowerMoments.witness (h : PowerMoments f k p l) (hp : 0 < p) :
    ∃ (c : K) (w : K → K), c ≠ 0 ∧ InitialMoments (group f k) w l ∧
      (∀ z ∈ group f k, (w z)^p * (amplitude f k z)^k = c) ∧
      ∀ z ∈ group f k, w z ≠ 0 := by
  obtain ⟨c,w,hc,hw,hl⟩ := h
  have hn (z : K) (hz : z ∈ group f k) : w z ≠ 0 := by
    intro hz'
    apply hc
    rw [← hl z hz,hz',zero_pow hp.ne',zero_mul]
  exact ⟨c,w,hc,hw,hl,hn⟩

theorem PowerMoments.reduce (h : PowerMoments f k p l) (hp : 0 < p) (he : p+e = k*k)
    (hs : (group f k).Nonempty) (hf : f = nodes (group f k)^k*M) :
    ∃ (A : Polynomial K) (c : K), c ≠ 0 ∧ A.natDegree+l < (group f k).card ∧
      ∀ z ∈ group f k, A.eval z ^ p * (derivative (nodes (group f k))).eval z ^ e *
        M.eval z ^ k = c := by
  obtain ⟨c,w,hc,hw,hl,hn⟩ := h.witness hp
  obtain ⟨A,hA,ha⟩ := hw.interpolate hs hn
  refine ⟨A,c,hc,hA,fun z hz => ?_⟩
  rw [ha z hz,mul_pow,mul_assoc ((w z)^p),← pow_add,he,pow_mul,← hl z hz,
    nodes_amplitude hz hf,mul_pow,mul_assoc]

theorem PowerMoments.count (h : PowerMoments f k p l) (hp : 0 < p)
    (hs : (group f k).Nonempty) : l < (group f k).card := by
  obtain ⟨_,w,_,hw,_,hn⟩ := h.witness hp
  obtain ⟨A,hA,_⟩ := hw.interpolate hs hn
  omega

end J2.Poles
