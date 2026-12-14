module

public import J2.Poles.Interpolate
public import J2.Poles.WeightValue
public import J2.Residue.TripleTests
public import J2.Residue.RootSum
public import J2.Poles.Split
public import J2.Poles.Face
public import J2.Residue.Prepare

/-! # Recovering moments on a single multiplicity class -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial Residue

open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R G : Plane K} {f : Polynomial K} {z J w : K}
    {D c B γ a b k p i r s N l : ℕ}

theorem weight_early (h : Chart (center z P) (center z Q) r s D c k)
    (hs : Sieve.children r s D c k (Sieve.survives r s k) = false)
    (hc : a.Coprime b) (he : b*((r+s)*D-c) = a*((r+s)*k-1))
    (hi : b*i+a*(r*k-1) < a*(s*k)) (ht : a*(r*k)+a*(s*k) ≤ b*N)
    (hw : Value (center z P) (center z (G*Q)) (r*k) N i w) : w = 0 := by
  obtain ⟨U,V,path,_,t⟩ := h.forced hs hc he
  obtain ⟨α,T,g⟩ := path.carry
  exact g.early hw (Nat.mul_pos h.rp h.kp) t.ap t.bp t.first t.second (d := 0)
    (by simp) (by rwa [add_zero]) (by rwa [add_zero,add_zero])

/-- The tests allow a term one degree lower. Successive vanishing moments
remove this correction without choosing a common test across the roots. -/
theorem Face.group_moments (h : Face r s D c B P Q f J)
    (hk : 0 < k) (hd : D < c*k) (hb : 0 < B) (hn : i < N)
    (hs : Sieve.children r s D c k (Sieve.survives r s k) = false)
    (hc : a.Coprime b) (he : b*((r+s)*D-c) = a*((r+s)*k-1))
    (hi : b*i+a*(r*k-1) = a*(s*k)) (ht : a*(r*k)+(a*(s*k)+1) ≤ b*N)
    (hw : ∀ j < l, Test P Q (r*B) N i j)
    (hz : ∀ z : K, 0 < f.rootMultiplicity z → f.rootMultiplicity z ≠ k →
      ∀ (G : Plane K) (v : K),
      Value (center z P) (center z (G*Q)) (r*f.rootMultiplicity z) N i v → v = 0) :
    ∃ w : K → K, InitialMoments (group f k) w l ∧
      ∀ z ∈ group f k, Value (center z P) (center z Q) (r*k) N i (w z) := by
  have hr : 0 < r := by have := h.left; omega
  obtain ⟨T,R,ht',_⟩ := prepared (by rw [h.first]; exact h.monic.pow r)
    (by rw [h.first,natDegree_pow,h.degree]) (Nat.mul_pos hr hb) (show 0 < N by omega) Q
  have hv : AtIndex P Q (r*B) N i (entry R i (r*B-1)) := ⟨_,_,ht',rfl⟩
  obtain ⟨w,_,hw'⟩ := hv.root_sum (c := 1) (by rw [map_one,one_mul,h.first])
    one_ne_zero h.monic h.degree hr hb hn
  have hw'' (z : K) (hx : z ∈ group f k) :
      Value (center z P) (center z Q) (r*k) N i (w z) := by
    have ho := (mem_group hk).mp hx
    simpa only [ho] using hw' z ((rootMultiplicity_pos h.monic.ne_zero).mp (by omega))
  refine ⟨w,?_,hw''⟩
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    obtain ⟨G,d,hG,h₀,h₁⟩ := hw j hj
    obtain ⟨u,hu,h₂⟩ := h₁.root_sum (c := 1) (by rw [map_one,one_mul,h.first])
      one_ne_zero h.monic h.degree hr hb hn
    have hm : (∑ z ∈ group f k, (z^j-d*z^(j-1))*w z) = 0 := by
      rw [← hu]
      refine (Finset.sum_congr rfl (g := u) ?_).trans
        (Finset.sum_subset (Finset.filter_subset _ _) ?_)
      · intro z hx
        have ho := (mem_group hk).mp hx
        have hv' := h₂ z ((rootMultiplicity_pos h.monic.ne_zero).mp (by omega))
        rw [ho] at hv'
        have hl := (h.chart ho hd).weight_value hs hc he hi ht (hw'' z hx) hv'
        simpa only [hG,eval_sub,eval_mul,eval_C,eval_pow,eval_X] using hl.symm
      intro z hx hne
      have ho := (GD.root_mem h.monic.ne_zero).mp hx
      exact hz z ho (mt (mem_group hk).mpr hne) G _
        (h₂ z ((rootMultiplicity_pos h.monic.ne_zero).mp ho))
    simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum] at hm
    by_cases hzero : j = 0
    · simpa only [h₀ hzero,zero_mul,sub_zero] using hm
    rwa [ih (j-1) (by omega) (by omega),mul_zero,sub_zero] at hm

theorem Data.group_moments (h : Data r s D c B γ P Q R f J)
    (hk : 0 < k) (hd : D < c*k) (hb : 0 < B) (hn : i < N)
    (hs : Sieve.children r s D c k (Sieve.survives r s k) = false)
    (hc : a.Coprime b) (he : b*((r+s)*D-c) = a*((r+s)*k-1))
    (hi : b*i+a*(r*k-1) = a*(s*k)) (ht : a*(r*k)+(a*(s*k)+1) ≤ b*N)
    (hw : ∀ j < l, Test P Q (r*B) N i j)
    (hz : ∀ z : K, 0 < f.rootMultiplicity z → f.rootMultiplicity z ≠ k →
      ∀ (G : Plane K) (v : K),
      Value (center z P) (center z (G*Q)) (r*f.rootMultiplicity z) N i v → v = 0) :
    ∃ w : K → K, InitialMoments (group f k) w l ∧
      ∀ z ∈ group f k, Value (center z P) (center z Q) (r*k) N i (w z) := by
  exact h.toFace.group_moments hk hd hb hn hs hc he hi ht hw hz

end J2.Poles
