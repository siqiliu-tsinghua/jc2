module

public import J2.Sixfold392.Table
public import J2.Local.Perturbed
public import J2.Univariate.Orders

/-! # The two distinct roots of the common quadratic -/

@[expose] public section
noncomputable section
namespace J2.Sixfold392
open Polynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α β : K} {e i j k l m n r : ℕ}

theorem Row.rest (h : Row P e d) :
    ∃ f : K[X], border P = X^e*f ∧ f.natDegree = e ∧ f.eval 0 ≠ 0 := by
  have hl : (border P).coeff (e*2) ≠ 0 := by rw [border_coeff]; exact h.last
  have hd : (border P).natDegree = e*2 := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr ?_) (le_natDegree_of_ne_zero hl)
    intro i hi
    rw [border_coeff]
    by_contra hn
    have hh := h.high _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_dir,idx_left,idx_right] at hh
    omega
  have ht : X^e ∣ border P := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [border_coeff]
    by_contra hn
    have hh := h.low _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_inward,idx_left,idx_right] at hh
    omega
  obtain ⟨f,hf⟩ := ht
  have hn : f.eval 0 ≠ 0 := by
    have hz : (border P).coeff e ≠ 0 := by rw [border_coeff]; exact h.first
    rw [hf,mul_comm] at hz
    rw [← coeff_zero_eq_eval_zero,← coeff_mul_X_pow f e 0,zero_add]
    exact hz
  rw [hf,natDegree_mul (by simp) (fun he => hn (by rw [he,eval_zero])),natDegree_X_pow] at hd
  exact ⟨f,hf,by omega,hn⟩

theorem Table.div (h : Table P Q d) : x K^38 ∣ localJac 24 28 P Q := by
  obtain ⟨L,A,B,t,c,_,_,he⟩ := h.eqn
  rw [he]
  exact dvd_mul_of_dvd_right (dvd_add (dvd_add (pow_dvd_pow _ (by decide))
    (dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide)) _))
    (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)) _

theorem Table.rel [CharZero K] (h : Table P Q d) : RowRel 6 7 (border P) (border Q) := by
  obtain ⟨T,hT⟩ := h.div
  have he := congrArg border hT
  rw [border_localJac] at he
  unfold RowRel
  norm_num at he ⊢
  apply mul_left_cancel₀ (show (4:K[X]) ≠ 0 by norm_num)
  linear_combination he


theorem Table.root [CharZero K] [IsAlgClosed K] (h : Table P Q d) :
    ∃ a b c : K, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      border P = C b*(X*(X-C a))^6 ∧ border Q = C c*(X*(X-C a))^7 ∧
      Starts (center a P) 6 ∧ Starts (center a Q) 7 := by
  obtain ⟨f,hf,hdf,hf₀⟩ := h.left.rest
  obtain ⟨g,hg,hdg,hg₀⟩ := h.right.rest
  have fn := ne_zero_of_natDegree_gt (show 0 < f.natDegree by omega)
  have gn := ne_zero_of_natDegree_gt (show 0 < g.natDegree by omega)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root f (by simp [degree_eq_natDegree fn,hdf])
  have an : a ≠ 0 := by rintro rfl; exact hf₀ ha
  have xn : (X:K[X]).rootMultiplicity a = 0 :=
    rootMultiplicity_eq_zero (by simpa [IsRoot] using an)
  have pn : border P ≠ 0 := by rw [hf]; exact mul_ne_zero (by simp) fn
  have qn : border Q ≠ 0 := by rw [hg]; exact mul_ne_zero (by simp) gn
  have pf : (border P).rootMultiplicity a = f.rootMultiplicity a := by
    rw [hf,rootMultiplicity_mul (mul_ne_zero (by simp) fn),order_pow X_ne_zero,xn]; simp
  have qg : (border Q).rootMultiplicity a = g.rootMultiplicity a := by
    rw [hg,rootMultiplicity_mul (mul_ne_zero (by simp) gn),order_pow X_ne_zero,xn]; simp
  have hm := h.rel.orders (by decide) pn qn
    (by rw [hf,natDegree_mul (by simp) fn,natDegree_X_pow]; omega) a
  rw [pf,qg] at hm
  have ho := (rootMultiplicity_pos fn).mpr ha
  have hd := order_le_degree f a
  have hf' : f.rootMultiplicity a = 6 := by omega
  have hg' : g.rootMultiplicity a = 7 := by omega
  obtain ⟨b,bn,hb⟩ := full_multiplicity fn hdf hf'
  obtain ⟨c,cn,hc⟩ := full_multiplicity gn hdg hg'
  exact ⟨a,b,c,an,bn,cn,by rw [hf,hb]; ring,by rw [hg,hc]; ring,
    row_center_starts pn (pf.trans hf'), row_center_starts qn (qg.trans hg')⟩

end J2.Sixfold392
