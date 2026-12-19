module

public import J2.Octuple.Signal
public import J2.Poles.Nodes

/-! # Leading moments for any number of octuple sites -/

@[expose] public section
namespace J2.Octuple
open Polynomial Residue Poles Eightfold Minors Hankel
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q B D : Plane K} {n j k : ℕ} {f : K[X]} {J : K} {v : K → K} {T : ℕ → Plane K}

theorem signals (h : Face 2 3 3 2 n P Q f J) :
    ∃ v : K → K, ∀ i ∈ group f 8, v i ≠ 0 ∧ Signal P Q i (v i) ∧
      Angle.Law (3*J) (amplitude f 8 i) (v i) := by
  have ha (i : K) : ∃ a, i ∈ group f 8 → a ≠ 0 ∧ Signal P Q i a ∧
      Angle.Law (3*J) (amplitude f 8 i) a := by
    by_cases hi : i ∈ group f 8
    · have hm := (mem_group (by decide : 0 < 8)).mp hi
      obtain ⟨F,hF,hn⟩ := order_factor h.monic.ne_zero i
      rw [hm] at hF
      rw [amplitude_factor hF]
      obtain ⟨a,he⟩ := signal_law h hm hF hn
      exact ⟨a,fun _ => he⟩
    exact ⟨0,fun h => (hi h).elim⟩
  exact Classical.skolem.mp ha

theorem marked_sum (h : Face 2 3 3 2 n P Q f J) (h0 : f.rootMultiplicity 0 = 1)
    (hm : ∀ z, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 8)
    (hv : ∀ i ∈ group f 8, Signal P Q i (v i)) (t : Piece P (y K^j*Q) B D (2*n) 30)
    (hi : k ≤ 3) (he : border B = border P := by rfl) :
    entry D k (2*n-1) = if k = 3 then ∑ i ∈ group f 8, i^j*v i else 0 := by
  have hz : f.IsRoot 0 := by
    by_contra h'
    rw [rootMultiplicity_eq_zero h'] at h0
    contradiction
  have hs : (0 :: (group f 8).toList).Nodup := by
    simp [Finset.nodup_toList,mem_group (by decide : 0 < 8),h0]
  have hp (i) (hi : i ∈ (group f 8).toList) : f.rootMultiplicity i = 8 :=
    (mem_group (by decide : 0 < 8)).mp (Finset.mem_toList.mp hi)
  have hh (i) (hpi : 0 < f.rootMultiplicity i) (hr : i ∉ (group f 8).toList) :
      Silent P (y K^j*Q) 2 (f.rootMultiplicity i) 30 k i := by
    rw [Finset.mem_toList,mem_group (by decide : 0 < 8)] at hr
    have h₁ := (hm i).resolve_right hr
    rw [show f.rootMultiplicity i = 1 by omega]
    rintro x ⟨B,T,ht,he,hx⟩
    by_contra hn
    have := ht.power_weight (by decide) he (by omega : k+2*6 < 30) (hx.trans_ne hn)
      ((h.source.multiple _).centered i) (by decide)
    omega
  obtain ⟨g,hg,hg'⟩ := t.gather (he.trans h.first) h.monic h.degree hz (by decide) (by omega)
    hs (by intro i h₁; rw [hp i h₁]; decide) hh
  have aux (i) (hi' : i ∈ group f 8) : g i = if k = 3 then i^j*v i else 0 := by
    have ht := Finset.mem_toList.mpr hi'
    apply hv i hi' j k hi _
    simpa only [hp i ht] using hg' i ht
  rw [← hg,← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset,
    Finset.sum_congr rfl aux]
  split <;> simp [*]

theorem leading_sum (h : Face 2 3 3 2 n P Q f J) (h0 : f.rootMultiplicity 0 = 1)
    (hm : ∀ z, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 8)
    (hv : ∀ i ∈ group f 8, Signal P Q i (v i))
    (t : ∀ j, Residue.Table P (y K^j*Q) (T j) (2*n) (j+3*n) 4) (j : ℕ) :
    At 3 (forward T (2*n) j) (∑ i ∈ group f 8, i^j*v i) := by
  have he {k : ℕ} := marked_sum (k:=k) h h0 hm hv ((t j).forward 30)
  have hd : X^3 ∣ forward T (2*n) j := by
    apply X_pow_dvd_iff.mpr
    intro k hk
    rw [forward,slice_coeff,he hk.le,ite_eq_right hk.ne]
  obtain ⟨g,hg⟩ := hd
  refine ⟨g,hg,?_⟩
  have hx : (forward T (2*n) j).coeff 3 = ∑ i ∈ group f 8, i^j*v i := by
    rw [forward,slice_coeff,he le_rfl,ite_eq_left rfl]
  rwa [hg,← zero_add 3,coeff_X_pow_mul,coeff_zero_eq_eval_zero] at hx

end J2.Octuple
