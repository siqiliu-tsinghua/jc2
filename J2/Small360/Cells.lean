module

public import J2.Twenty345.Short
public import J2.RationalMinors.Crossing
public import J2.Minors.Leading

/-! # Initial terms of the first weighted residues -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}
open Twenty345 Minors RationalMinors

theorem early (h : Face 2 3 5 4 m P Q f J) (hm : 0 < m)
    (ht : ∀ t, f.rootMultiplicity t ≤ 3) (hi : i < 7)
    (hh : i < 6 ∨ ∀ t, f.rootMultiplicity t ≤ 2)
    (hw : AtIndex P (G*Q) (2*m) 128 i v) : v = 0 := by
  obtain ⟨w,he,hv⟩ := AtIndex.root_sum (r := 2) (m := m) hw (c := 1)
    (by rw [map_one,one_mul,h.first]) one_ne_zero h.monic h.degree
    (by decide) hm (by omega)
  rw [← he]
  apply Finset.sum_eq_zero
  intro t hx
  have hm := (GD.root_mem h.monic.ne_zero).mp hx
  have hl := hv t ((rootMultiplicity_pos h.monic.ne_zero).mp hm)
  have := ht t
  by_cases ha : f.rootMultiplicity t = 3
  · rw [ha] at hl
    have hi' := hh.resolve_right (fun e => by have := e t; omega)
    exact weight_early (h.chart ha (by decide)) (a := 3) (b := 2)
      (by decide +kernel) (by decide) rfl (by omega) (by decide) hl
  by_cases hb : f.rootMultiplicity t = 2
  · rw [hb] at hl
    exact weight_early (h.chart hb (by decide)) (a := 7) (b := 3)
      (by decide +kernel) (by decide) rfl (by omega) (by decide) hl
  rw [show f.rootMultiplicity t = 1 by omega] at hl
  exact h.five_early hi.le hl


omit [CharZero K] [IsAlgClosed K] in
theorem anti (he : ∀ j ≤ 2*k, X^i ∣ M j)
    (hz : ∀ j < k, (M j).coeff i = 0) (hn : (M k).coeff i ≠ 0) :
    Sharp (principal M (k+1)).det ((k+1)*i) := by
  have hj (j : ℕ) (hh : j ≤ 2*k) : At i (M j) ((M j).coeff i) := by
    obtain ⟨L,hL⟩ := he j hh
    refine ⟨L,hL,?_⟩
    rw [hL,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self,coeff_zero_eq_eval_zero]
  have hd := At.det (r := fun _ : Fin (k+1) => i) (s := fun _ => 0)
    (A := principal M (k+1))
    (G := hank (fun j => (M j).coeff i) (k+1))
    (fun a b => hj (a.val+b.val) (by omega))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    mul_zero,add_zero] at hd
  refine ⟨?_,hd.coeff.trans_ne fun he => hn (initial_step (l := fun j => (M j).coeff i) hz he)⟩
  obtain ⟨p,hp,_⟩ := hd
  exact ⟨p,hp⟩

omit [CharZero K] [IsAlgClosed K] in
theorem holes (ht : Minors.Table P Q B m 128 d M)
    (h : ∀ j < k, (M j).coeff i = 0) (hk : k ≤ 2*d+1) :
    ∀ j < k, Test P Q m 128 i j := by
  intro j hj
  obtain ⟨U,hU,he⟩ := ht j (by omega)
  exact Test.plain ⟨_,_,hU,by rw [← slice_coeff,he,h j hj]⟩

theorem delay (h : Face 2 3 5 4 m P Q f J) (hm : 0 < m)
    (ht : ∀ t, f.rootMultiplicity t ≤ 3) (hv : Minors.Table P Q B (2*m) 128 d M)
    (hi : i ≤ 7) (hh : i ≤ 6 ∨ ∀ t, f.rootMultiplicity t ≤ 2) :
    ∀ j ≤ 2*d, X^i ∣ M j := by
  intro j hj
  obtain ⟨U,hU,he⟩ := hv j hj
  apply X_pow_dvd_iff.mpr
  intro k hk
  exact early h hm ht (i := k) (by omega) (hh.imp_left (by omega))
    (G := y K^j) ⟨_,_,hU,by rw [← slice_coeff,he]⟩

omit [CharZero K] [IsAlgClosed K] in
theorem tests {w p e : ℕ} (hc : Cap m w p e 128 d M)
    (he : ∀ j ≤ 2*d, X^i ∣ M j) (hk : k ≤ d+1)
    (hi : ∀ h, 0 < h → h ≤ k → h*i < 128 ∧ h*i ≤ h*e+h*h*p ∧ (h*e+h*h*p)*m < h*h*w+h*i*m) :
    ∀ j < k, (M j).coeff i = 0 := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_contra hn
    have hh := anti (M := M) (k := j) (fun r hr => he r (by omega))
      (fun r hr => ih r hr (by omega)) hn
    obtain ⟨hl,hu,hh'⟩ := hi (j+1) (by omega) (by omega)
    apply hh.2
    apply hc (by omega) (by omega) hl (n := (j+1)*e+(j+1)*(j+1)*p-(j+1)*i) (by omega) _ hh.1
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right m hu
    omega

end J2.Small360
