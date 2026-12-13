module

public import J2.Poles.Split

/-! # Decomposing the contribution above a squarefree factor -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] [IsAlgClosed K] {P Q B R : Plane K}
  {r k N i : ℕ} {f : Polynomial K}

theorem Piece.sum_roots (h : Piece P Q B R (r*k) N) (hb : border B = f^r)
    (hf : f.Monic) (hd : f.natDegree = k) (hs : f.Separable) (hr : 0 < r)
    (hk : 0 < k) (hi : i < N) :
    ∃ l : List K, l.length = k ∧ entry R i (r*k-1) = l.sum ∧
      ∀ v ∈ l, ∃ z : K, f.IsRoot z ∧ Value (center z P) (center z Q) r N i v := by
  induction k using Nat.strong_induction_on generalizing B R f with
  | h k ih =>
    by_cases h₁ : k = 1
    · subst h₁
      rw [mul_one] at h
      let z := -f.coeff 0
      have hz : f = X-C z := by rw [show z = _ from rfl,map_neg,sub_neg_eq_add]; exact hf.eq_X_add_C hd
      refine ⟨[entry R i (r-1)],rfl,by simp,?_⟩
      intro v hv
      obtain rfl := List.mem_singleton.mp hv
      refine ⟨z,by rw [hz]; simp,_,_,h.shift z,?_,shift_entry h.low hr z i⟩
      rw [border_center,hb,hz,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right]
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root f (by
      rw [degree_eq_natDegree hf.ne_zero,hd]; exact_mod_cast hk.ne')
    have ho : f.rootMultiplicity z = 1 := le_antisymm (rootMultiplicity_le_one_of_separable hs z)
      ((rootMultiplicity_pos hf.ne_zero).mpr hz)
    obtain ⟨g,U,V,v,hm,hd',_,he,hv,hg,hz',ht⟩ :=
      h.at_root hb hf hd ho hr (by decide) (by omega) hi
    have hgs : g.Separable := hs.of_dvd ⟨_,he.trans (mul_comm _ _)⟩
    obtain ⟨l,hl,he',hw⟩ := ih (k-1) (by omega) hv hg hm hd' hgs (by omega)
    rw [mul_one] at hz'
    refine ⟨v::l,by simp [hl]; omega,by rw [ht,he',List.sum_cons],?_⟩
    intro w hmem
    rcases List.mem_cons.mp hmem with rfl|hm
    · exact ⟨z,hz,hz'⟩
    obtain ⟨x,hx,hu⟩ := hw w hm
    exact ⟨x,by rw [IsRoot,he,eval_mul,hx.eq_zero,mul_zero],hu⟩

end J2.Residue
