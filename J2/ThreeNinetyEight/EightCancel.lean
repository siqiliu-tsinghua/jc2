module

public import J2.ThreeNinetyEight.EightTwo
public import J2.Octuple.Moments
import J2.ThreeEightyNine.Quartic.Weights

/-! # Vanishing of the first two sums and the four-site obstruction -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight.Extra
open Polynomial Residue Poles Minors Octuple RationalMinors ExtraOctuple Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R B : Plane K} {f g A : K[X]} {J z w u : K}
    {h i j k l m n d : ℕ} {M L : ℕ → K[X]}

open scoped Classical

variable {v : K → K} (t : Input P Q f J) (h0 : f.rootMultiplicity 0 = 1)
    (low : ∀ x, f.rootMultiplicity x ≤ 1 ∨ f.rootMultiplicity x = 8)
    (hv : ∀ i ∈ group f 8, Signal (left P) (right Q) i (v i))
include t h0 low hv

theorem Input.leading (g : Minors.Table (left P) (right Q) B 66 30 n M)
    (he : border B = border (left P)) (hi : i ≤ 2*n) :
    At 3 (M i) (∑ x ∈ group f 8, x^i*v x) := by
  obtain ⟨R,hR,hM⟩ := g i hi
  have hs {k} (hk : k ≤ 3) : (M i).coeff k =
      if k = 3 then ∑ x ∈ group f 8, x^i*v x else 0 := by
    rw [← hM,slice_coeff]
    exact marked_sum t.face h0 low hv hR hk he
  have hd : X^3 ∣ M i := X_pow_dvd_iff.mpr fun k hk => by rw [hs hk.le,ite_eq_right hk.ne]
  obtain ⟨L,hL⟩ := hd
  refine ⟨L,hL,?_⟩
  have hx := hs le_rfl
  rw [ite_eq_left rfl,hL,← zero_add 3,coeff_X_pow_mul,coeff_zero_eq_eval_zero] at hx
  exact hx

theorem Input.singular (hz : f.rootMultiplicity z = 8) (hh : 1 ≤ h) (hh' : h ≤ 2) :
    (Matrix.of fun r s : Fin h => ∑ x ∈ group f 8, x^(r.val+s.val)*v x).det = 0 := by
  by_contra hn
  apply t.vanish hz low hh hh'
  intro B L g e
  have ht := At.det (r := fun _ : Fin h => 3) (s := fun _ => 0)
    (A := principal L h)
    (G := Matrix.of fun r s : Fin h => ∑ x ∈ group f 8, x^(r.val+s.val)*v x)
    fun r s' => t.leading h0 low hv g e (i := r.val+s'.val) (by omega)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Finset.sum_const_zero,
    add_zero,mul_comm] at ht
  refine ⟨?_,ht.coeff.trans_ne hn⟩
  obtain ⟨L',hL',_⟩ := ht
  exact ⟨L',hL'⟩

theorem Input.cancel (hz : f.rootMultiplicity z = 8) :
    ∑ x ∈ group f 8, v x = 0 ∧ ∑ x ∈ group f 8, x*v x = 0 := by
  have h₁ := t.singular h0 low hv hz (h := 1) (by decide) (by decide)
  have h₂ := t.singular h0 low hv hz (h := 2) (by decide) le_rfl
  rw [Matrix.det_fin_one] at h₁
  rw [Matrix.det_fin_two] at h₂
  norm_num at h₁ h₂
  rw [h₁,zero_mul,zero_sub,neg_eq_zero] at h₂
  exact ⟨h₁,(mul_eq_zero.mp h₂).elim id id⟩

omit hv in
theorem Input.four (ht : (group f 8).card = 4) : False := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (group f 8).card by omega)
  obtain ⟨v,hv⟩ := signals t.face
  obtain ⟨h₁,h₂⟩ := t.cancel h0 low (v := v) (fun i hi => (hv i hi).2.1)
    ((mem_group (by decide : 0 < 8)).mp hx)
  exact ThreeEightyNine.Quartic.moments t.face h0 low ht (v := v) (fun i hi => (hv i hi).1)
    (fun i hi => (hv i hi).2.2) h₁ h₂

end J2.ThreeNinetyEight.Extra
