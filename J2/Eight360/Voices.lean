module

public import J2.Eight360.Pole
public import J2.ExtraOctuple.Cancel

/-! # The two alternatives for a triple of octuple residues -/

@[expose] public section
noncomputable section
namespace J2.Eight360
open Polynomial Poles Residue
open scoped Classical

open Minors Octuple
variable {K : Type*} [Field K] {P Q H U V T : Plane K} {f g : K[X]} {J z w u a b : K}
    {h i j k l m n d : ℕ} {M L : ℕ → K[X]}
variable {c : K}

theorem at_of {v : K} (he : ∀ i ≤ k, f.coeff i = if i = k then v else 0) :
    At k f v := by
  have hd : X^k ∣ f := X_pow_dvd_iff.mpr fun i hi => by rw [he i hi.le,ite_eq_right hi.ne]
  obtain ⟨g,hg⟩ := hd
  refine ⟨g,hg,?_⟩
  have hx := he _ le_rfl
  rw [ite_eq_left rfl,← zero_add k,hg,coeff_X_pow_mul,coeff_zero_eq_eval_zero] at hx
  exact hx

def trace3 (z w u a b c : K) (i : ℕ) : K := z^i*a+w^i*b+u^i*c

def nonzero (h : ℕ) (g : ℕ → K) : Prop :=
  (Matrix.of fun r s : Fin h => g (r.val+s.val)).det ≠ 0

theorem leading_of {g : ℕ → K} (hh : 1 ≤ h) (hh' : h ≤ 3) (hn : nonzero h g)
    (he : ∀ {B L}, Minors.Table P Q B 60 n 2 L → border B = border P →
      ∀ i ≤ 4, At (k+d*i) (L i) (g i)) :
    Leading P Q n h (k*h+d*h*(h-1)) := by
  intro B L t hB
  have h₀ : ∀ r s : Fin h, At (k+d*r.val+d*s.val) (L (r.val+s.val)) (g (r.val+s.val)) := by
    intro r s
    rw [add_assoc,← mul_add]
    exact he t hB _ (by omega)
  have ht := At.det (r := fun r : Fin h => k+d*r.val) (s := fun s => d*s.val)
    (A := principal L h) (G := Matrix.of fun r s : Fin h => g (r.val+s.val)) h₀
  have hsum : (∑ r : Fin h, (k+d*r.val)) + (∑ s : Fin h, d*s.val) = k*h+d*h*(h-1) := by
    interval_cases h <;> norm_num [Fin.sum_univ_succ] <;> ring
  rw [hsum] at ht
  refine ⟨?_,ht.coeff.trans_ne hn⟩
  obtain ⟨L',hL',_⟩ := ht
  exact ⟨L',hL'⟩

def Reach (P Q U V : Plane K) (z w u : K) : Prop :=
  ∀ {a b c}, Signal U V z a → Signal U V w b → Signal U V u c →
    ∀ h, 1 ≤ h → h ≤ 3 → nonzero h (trace3 z w u a b c) → Tight P Q h

private theorem three_det (a b c z w u : K) :
    (Matrix.of fun r s : Fin 3 => trace3 z w u a b c (r.val+s.val)).det =
      a*b*c*(z-w)^2*(w-u)^2*(z-u)^2 := by
  rw [Matrix.det_fin_three]
  norm_num [trace3]
  ring

theorem Reach.joint [CharZero K] [IsAlgClosed K] (hr : Reach P Q U V z w u)
    (h : Face 2 3 3 2 n U V f J) (s : Trio f z w u)
    (hv : ∃ a b c, Signal U V z a ∧ Signal U V w b ∧ Signal U V u c ∧
      (a+b+c ≠ 0 ∨ z*a+w*b+u*c ≠ 0)) : Joint P Q := by
  obtain ⟨a,b,c,sa,sb,sc,hv⟩ := hv
  by_cases hx : a+b+c = 0
  · right
    constructor
    · apply hr sa sb sc 2 (by decide) (by decide)
      unfold nonzero
      rw [Matrix.det_fin_two]
      norm_num [trace3,hx]
      exact hv.resolve_left (not_not.mpr hx)
    obtain ⟨a,ha,sa⟩ := signal h (s.high z (by simp))
    obtain ⟨b,hb,sb⟩ := signal h (s.high w (by simp))
    obtain ⟨c,hc,sc⟩ := signal h (s.high u (by simp))
    apply hr sa sb sc 3 (by decide) (by decide)
    unfold nonzero
    rw [three_det]
    have hn := s.distinct
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc)
      (pow_ne_zero _ (sub_ne_zero.mpr hn.2.1.1))) (pow_ne_zero _ (sub_ne_zero.mpr hn.2.2.1)))
      (pow_ne_zero _ (sub_ne_zero.mpr hn.2.1.2))
  left
  apply hr sa sb sc 1 (by decide) (by decide)
  unfold nonzero
  rw [Matrix.det_fin_one]
  norm_num [trace3]
  exact hx

end J2.Eight360
