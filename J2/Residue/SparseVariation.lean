module

public import J2.Residue.NextAmplitude
public import J2.Residue.Linear

/-! # Reading a linear variation through nonconsecutive gaps -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] {P Q H G R B V : Plane K} {m N i : ℕ} {v z J : K}

/-- Every decomposition into positive parts meets a missing row. -/
def SeparatedRow (G : ℕ → Prop) (i : ℕ) : Prop :=
  0 < i ∧ ∀ j, 0 < j → j < i → G j ∨ G (i-j)

theorem SeparatedRow.product {G : ℕ → Prop} (h : SeparatedRow G i)
    (hp : ∀ j < i, G j → coeffX P j = 0) (hq : ∀ j < i, G j → coeffX Q j = 0) :
    coeffX (P*Q) i = border P*coeffX Q i+coeffX P i*border Q := by
  rw [coeffX_mul,Finset.sum_range_succ,tsub_self,coeffX_zero,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr h.1),tsub_zero,coeffX_zero]
  intro j hj hne
  have hl := Finset.mem_range.mp hj
  rcases h.2 j (by omega) hl with e|e
  · rw [hp j hl e,zero_mul]
  rw [hq (i-j) (by omega) e,mul_zero]

theorem AtIndex.sparse_variation {D : ℕ → Prop}
    (h : AtIndex P Q m N i v) (hn : i < N) (hm : 0 < m)
    (hd : (border P).natDegree = m) (hi : SeparatedRow D i)
    (hg : ∀ j < i, D j → SeparatedRow D j)
    (hs : ∀ j < i, D j → coeffX P j = 0) (ht' : ∀ j < i, D j → coeffX Q j = 0) :
    Amplitude (border P^2) (border P*coeffX Q i-coeffX P i*border Q) v := by
  obtain ⟨B,R,h,hr⟩ := h
  obtain ⟨V,H,Z,T,_,hp,hq⟩ := h.data
  have hp₀ := border_of_pad hp (by omega)
  have hq₀ := border_of_pad hq (by omega)
  rw [map_mul] at hp₀
  rw [map_add,map_mul,map_mul] at hq₀
  have he : x K^N ∣ P-B*V := ⟨Z,by rw [hp]; ring⟩
  have hp' : border P ≠ 0 := by rintro e; rw [e,natDegree_zero] at hd; omega
  have hv := right_ne_zero_of_mul (hp₀ ▸ hp')
  have hu : (border V).natDegree = 0 := by
    rw [hp₀,natDegree_mul h.monic.border_ne hv,h.monic.border_degree] at hd
    omega
  have he' : x K^N ∣ Q-(R*V+H*B) := ⟨T,by rw [hq]; ring⟩
  have hf (j : ℕ) (hj : j < i) (hdj : D j) :
      coeffX B j = 0 ∧ coeffX V j = 0 ∧ coeffX R j = 0 ∧ coeffX H j = 0 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have t := hg j hj hdj
      have e := coeffX_eq he (hj.trans hn)
      rw [hs j hj hdj,t.product (fun l hl a => (ih l hl (hl.trans hj) a).1)
        (fun l hl a => (ih l hl (hl.trans hj) a).2.1)] at e
      have hb : border B ∣ coeffX B j*border V := ⟨-coeffX V j,by linear_combination -e⟩
      have hb' := eq_zero_of_dvd_of_natDegree_lt hb
        (natDegree_mul_le.trans_lt (by
          have := upper_below h.monic hm t.1
          rw [h.monic.border_degree,hu]; omega))
      rw [hb',add_zero] at e
      have vb := (mul_eq_zero.mp hb').resolve_right hv
      have vv := (mul_eq_zero.mp e.symm).resolve_left h.monic.border_ne
      have ht := coeffX_eq he' (hj.trans hn)
      rw [ht' j hj hdj,coeffX_add,t.product (fun l hl a => (ih l hl (hl.trans hj) a).2.2.1)
        (fun l hl a => (ih l hl (hl.trans hj) a).2.1),
        t.product (fun l hl a => (ih l hl (hl.trans hj) a).2.2.2)
        (fun l hl a => (ih l hl (hl.trans hj) a).1),
        vb,vv,mul_zero,mul_zero,zero_add,zero_add] at ht
      have hR : coeffX R j = 0 := by
        have hl : Bound (axis 1) R (↑(m-1:ℕ)) := by
          rw [Nat.cast_sub hm,Nat.cast_one]; exact h.low
        have hh : border B ∣ coeffX R j*border V := ⟨-coeffX H j,by linear_combination -ht⟩
        exact (mul_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt hh (natDegree_mul_le.trans_lt
          (by rw [h.monic.border_degree,hu]; have := hl.horizontal_degree j; omega)))).resolve_right hv
      rw [hR,zero_mul,zero_add] at ht
      exact ⟨vb,vv,hR,(mul_eq_zero.mp ht.symm).resolve_right h.monic.border_ne⟩
  have hp₁ := coeffX_eq he hn
  have hq₁ := coeffX_eq he' hn
  rw [hi.product (fun j hj e => (hf j hj e).1) (fun j hj e => (hf j hj e).2.1)] at hp₁
  rw [coeffX_add,hi.product (fun j hj e => (hf j hj e).2.2.1) (fun j hj e => (hf j hj e).2.1),
    hi.product (fun j hj e => (hf j hj e).2.2.2) (fun j hj e => (hf j hj e).1)] at hq₁
  have hb : border P ∣ border B := by
    have he := eq_C_of_natDegree_eq_zero hu
    have hc : (border V).coeff 0 ≠ 0 := fun hh => hv (by rw [he,hh,map_zero])
    refine ⟨C ((border V).coeff 0)⁻¹,?_⟩
    rw [hp₀,mul_assoc,he,coeff_C_zero,← map_mul,mul_inv_cancel₀ hc,map_one,mul_one]
  obtain ⟨h₁,h₂⟩ := varied_remainder h.monic (by omega) hi.1 h.low hu hr
  refine ⟨border V^2*(border B*coeffX R i-coeffX B i*border R),?_,?_,?_⟩
  · rwa [natDegree_pow,hd]
  · rw [natDegree_pow,hd,leadingCoeff_pow,hp₀]
    exact h₂
  rw [hp₀,hq₀,hp₁,hq₁]
  rw [hp₀] at hb
  exact (pow_dvd_pow_of_dvd hb 2).trans ⟨border V*coeffX H i-coeffX V i*border H,by ring⟩

end J2.Residue
