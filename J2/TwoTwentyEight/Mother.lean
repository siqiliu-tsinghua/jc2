module

public import J2.TwoTwentyEight.Twin
public import J2.GD.Orders

/-! # The quadratic factor and degree-eight clock for two sevens -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q R H : Plane K}
    {f g : Polynomial K} {J z : K} {M T : Polynomial K}

def span (K : Type*) [Field K] : Polynomial K := X*(X-1)

theorem span_monic : (span K).Monic := by
  simpa [span] using monic_X.mul (monic_X_sub_C (1:K))

theorem span_degree : (span K).natDegree = 2 := by
  rw [span,← C_1,natDegree_X_mul (X_sub_C_ne_zero _),natDegree_X_sub_C]

theorem span_simple (z : K) : (span K).rootMultiplicity z ≤ 1 := by
  rw [span,rootMultiplicity_mul span_monic.ne_zero]
  by_cases hz : z = 0
  · rw [rootMultiplicity_eq_zero (p := X-1) (by simp [IsRoot,hz]),add_zero]
    exact (order_le_degree X z).trans_eq natDegree_X
  rw [rootMultiplicity_eq_zero (p := X) (by simpa [IsRoot]),zero_add]
  exact (order_le_degree _ _).trans_eq (by simpa only [map_one] using natDegree_X_sub_C (1:K))

structure Mother (f M : Polynomial K) : Prop where
  factor : f = span K^7*M
  monic : M.Monic
  degree : M.natDegree = 2
  left : M.eval 0 ≠ 0
  right : M.eval 1 ≠ 0

/-- Local data shared by the full and nonconstant leading columns. -/
structure Sevens (P Q : Plane K) (f : Polynomial K) (J : K) : Prop extends
    Poles.Face 2 3 4 3 16 P Q f J where
  leftRoot : f.rootMultiplicity 0 = 7
  rightRoot : f.rootMultiplicity 1 = 7
  simple : ∀ t : K, t ≠ 0 → t ≠ 1 → f.rootMultiplicity t ≤ 1
  hp : Bound (axis 1) P 32
  hq : Bound (axis 1) Q 48

theorem Twin.core (h : Twin P Q R f J) : Sevens P Q f J :=
  ⟨h.toFace,h.leftRoot,h.rightRoot,h.simple,h.table.monic.bound,
   h.table.second.axis_of_level (by decide)⟩

theorem Sevens.top (h : Sevens P Q f J) : (slice P 32).eval 0 = 1 := by
  rw [slice_border,h.first,← show (f^2).natDegree = 32 by rw [natDegree_pow,h.degree]]
  exact (h.monic.pow 2).coeff_natDegree

theorem Sevens.factor (h : Sevens P Q f J) : ∃ M, Mother f M := by
  obtain ⟨g,hg,hn⟩ := order_factor h.monic.ne_zero 0
  rw [h.leftRoot,map_zero,sub_zero] at hg
  have hg' : g ≠ 0 := by intro he; exact hn (by simp [he])
  have ho := h.rightRoot
  rw [hg,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hg'),
    rootMultiplicity_eq_zero (by simp [IsRoot]),zero_add] at ho
  obtain ⟨M,hm,hr⟩ := order_factor hg' 1
  rw [ho,map_one] at hm
  have hf : f = span K^7*M := by rw [hg,hm,span,mul_pow,mul_assoc]
  have hu : M.Monic := (span_monic.pow 7).of_mul_monic_left (hf ▸ h.monic)
  refine ⟨_,hf,hu,?_,?_,hr⟩
  · have hd := h.degree
    rw [hf,natDegree_mul (span_monic.pow 7).ne_zero hu.ne_zero,
      natDegree_pow,span_degree] at hd
    omega
  intro he
  exact hn (by rw [hm,eval_mul,he,mul_zero])

theorem Mother.clock [CharZero K] [IsAlgClosed K] (hm : Mother f M) (h : Sevens P Q f J) :
    ∃ T : Polynomial K, T.natDegree = 8 ∧
      17*derivative (span K)*M*T-span K*derivative M*T-4*span K*M*derivative T = 1 := by
  obtain ⟨U,hu⟩ := h.clock
  have hn := mul_ne_zero (span_monic (K:=K)).ne_zero hm.monic.ne_zero
  have hz : span K*M ∣ f := by
    rw [hm.factor]
    exact mul_dvd_mul (dvd_pow_self _ (by decide)) (dvd_refl _)
  have hd : span K*M ∣ U := by
    apply GD.dvd_of_orders hn
    intro z
    by_cases ht : (span K*M).IsRoot z
    · have ha := (rootMultiplicity_pos hu.nonzero).mpr
        (hu.at_root (dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr ht).trans hz))).1
      suffices (span K*M).rootMultiplicity z ≤ 1 from this.trans ha
      by_cases h₀ : z = 0
      · subst z
        rw [rootMultiplicity_mul hn,rootMultiplicity_eq_zero hm.left,add_zero]
        exact span_simple _
      by_cases h₁ : z = 1
      · subst z
        rw [rootMultiplicity_mul hn,rootMultiplicity_eq_zero hm.right,add_zero]
        exact span_simple _
      exact ((le_rootMultiplicity_iff hu.nz).mpr
        ((pow_rootMultiplicity_dvd ..).trans hz)).trans (h.simple z h₀ h₁)
    rw [rootMultiplicity_eq_zero ht]
    omega
  obtain ⟨T,hT⟩ := hd
  have ht : T ≠ 0 := right_ne_zero_of_mul (hT ▸ hu.nonzero)
  have hh := natDegree_mul hn ht
  rw [← hT,natDegree_mul span_monic.ne_zero hm.monic.ne_zero,span_degree,hm.degree] at hh
  refine ⟨T,?_,?_⟩
  · have he := hu.degree (by rw [h.degree]; decide) (by omega)
    rw [h.degree] at he
    omega
  have he := hu.eqn
  rw [hT,hm.factor,map_one,derivative_mul,derivative_pow,derivative_mul,derivative_mul] at he
  apply mul_left_cancel₀ hu.nz
  rw [hm.factor]
  norm_num [map_ofNat] at he
  linear_combination he

end J2.TwoTwentyEight
