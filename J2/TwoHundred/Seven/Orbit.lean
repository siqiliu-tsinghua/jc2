module

public import J2.TwoHundred.Seven.Exchange
public import J2.Exchange.Highest

/-! # The sevenfold orbit gives a constant and a linear initial part -/

@[expose] public section
noncomputable section
namespace J2.TwoHundred.Seven
open MvPolynomial Residue

variable {K : Type*} [Field K] {a b c d : K} {g : Polynomial K} {P : Plane K}

/-- Order the coefficients of a monic cubic by decreasing degree. -/
def cubic (d c b : K) := Polynomial.X^3 + Polynomial.C d*Polynomial.X^2 +
    Polynomial.C c*Polynomial.X + Polynomial.C b

theorem cubic_form (hm : g.Monic) (hd : g.natDegree = 3) :
    g = cubic (g.coeff 2) (g.coeff 1) (g.eval 0) := by
  have hh := g.as_sum_range_C_mul_X_pow
  have ht : g.coeff 3 = 1 := hd ▸ hm.coeff_natDegree
  rw [hd] at hh
  norm_num [Finset.sum_range_succ,ht] at hh
  rw [cubic,← Polynomial.coeff_zero_eq_eval_zero]
  linear_combination hh

abbrev slope := dir (-1) 1
abbrev cone (a : K) (g : Polynomial K) := reindex slope 3 1 (vertical (factor a g))
abbrev liftX (a : K) (g : Polynomial K) := x K^2*vertical (factor a g)

theorem vertical_slope (hd : g.natDegree ≤ 3) : Bound slope (vertical g) 3 := by
  intro m hm
  have hv : entry (vertical g) (m 0) (m 1) ≠ 0 := by
    rw [entry,idx_eta]
    exact mem_support_iff.mp hm
  rw [← coeffX_coeff,coeffX_vertical] at hv
  split at hv
  · have he := Polynomial.le_natDegree_of_ne_zero hv
    rw [wt_dir]; omega
  simp at hv

theorem factor_slope (a : K) (hd : g.natDegree = 3) :
    Bound slope (vertical (factor a g)) 3 := by
  rw [factor,map_mul,vertical_C]
  exact (vertical_slope hd.le).C_mul _

theorem liftX_formula (a : K) (hd : g.natDegree = 3) :
    Bound slope (liftX a g) 1 ∧ reindex slope 1 1 (liftX a g) = cone a g := by
  have hx : Bound slope (x K^2) (-2) := (bound_x K _).pow 2
  have ht := factor_slope a hd
  have he : reindex slope (-2) 1 (x K^2) = 1 := by
    rw [show x K^2 = monomial (idx 2 0) 1 by simp [monomial_pair],reindex_term]
    norm_num [wt_dir,slope]
  refine ⟨hx.mul ht,?_⟩
  change reindex slope (-2+3) 1 _ = _
  rw [liftX,hx.reindex_mul ht,he,one_mul]

theorem cone_base (a : K) (hm : g.Monic) (hd : g.natDegree = 3) :
    border (cone a g) = Polynomial.C (a^2)⁻¹*Polynomial.X^3 := by
  rw [cone,factor,map_mul,vertical_C,reindex_C_mul,map_mul,border_C]
  congr 1
  rw [cubic_form hm hd,cubic]
  have he (k : ℕ) (u : K) :
      reindex slope 3 1 (C u*y K^k) = C u*(x K^(3-(k:ℤ)).toNat*y K^k) := by
    simpa only [pow_zero,one_mul,Nat.cast_zero,zero_mul,zero_add,slope,dir_one,mul_one] using
      reindex_xy slope 3 0 k u
  simp only [map_add,map_mul,map_pow,vertical_C,vertical_X]
  rw [show y K^3 = C 1*y K^3 by simp,show (C (g.coeff 1)*y K) =
    C (g.coeff 1)*y K^1 by rw [pow_one],show C (g.eval 0) = C (g.eval 0)*y K^0 by simp,
    he,he,he,he]
  norm_num

theorem small (P : Plane K) : Bound Exchange.inner P 0 := by
  intro m _
  rw [wt_inward]
  omega

theorem cone_jet (ha : a ≠ 0) (hm : g.Monic) (hd : g.natDegree = 3) :
    ∃ W : Plane K, Bound Exchange.inner W (-3) ∧
      center a (cone a g) = C a + 3*y K + W := by
  obtain ⟨U,hu⟩ := x_dvd (show border (cone a g-C (a^2)⁻¹*y K^3) = 0 by
    rw [map_sub,cone_base a hm hd,map_mul,border_C,map_pow,border_y,sub_self])
  let Z := C (a^2)⁻¹*(y K+3*C a)
  have hy : Bound Exchange.inner (y K) (-2) := bound_y _ _
  have hx : Bound Exchange.inner (x K) (-3) := bound_x _ _
  refine ⟨y K^2*Z+x K*center a U,(((hy.pow 2).mul (small Z)).mono (by decide)).add
    ((hx.mul (small _)).mono (by decide)),?_⟩
  rw [sub_eq_iff_eq_add'.mp hu,map_add,map_mul,map_mul,map_pow,center,subst_x,subst_C,subst_y]
  have he : C (a^2)⁻¹ * C a^2 = (1 : Plane K) := by
    rw [← map_pow,← map_mul,inv_mul_cancel₀ (pow_ne_zero _ ha),map_one]
  unfold Z
  linear_combination (C a+3*y K)*he

theorem leading [CharZero K] (ha : a ≠ 0) (hm : g.Monic) (hd : g.natDegree = 3) :
    Exchange.Leading slope (liftX a g) (y K-liftX a g) a a (-2) := by
  obtain ⟨hb,he⟩ := liftX_formula a hd
  obtain ⟨W,hw,hW⟩ := cone_jet ha hm hd
  have hy : Bound Exchange.inner (y K) (-2) := bound_y K _
  have hs : Bound Exchange.inner (C (-2)*y K-W) (-2) :=
    (hy.C_mul _).sub (hw.mono (by decide))
  have ht : center a (reindex slope 1 1 (y K-liftX a g)) = C (-2)*y K-W := by
    rw [map_sub,he,map_sub,hW,
      show reindex slope 1 1 (y K) = y K from by
        rw [show y K = monomial (idx 0 1) 1 by simp [monomial_pair],reindex_monomial]
        norm_num [wt_dir,slope],
      center,subst_y,map_neg,map_ofNat]
    ring
  refine ⟨hb,(bound_y K _).sub hb,small _,ht.symm ▸ hs,?_,?_,ha,by norm_num⟩
  · have hl : Bound Exchange.inner (3*y K) (-2) := by
      simpa only [map_ofNat] using hy.C_mul (3:K)
    rw [he,hW,map_add,map_add,hl.face_zero (by decide),hw.face_zero (by decide),
      add_zero,add_zero]
    exact (isWeightedHomogeneous_C Exchange.inner a).weightedHomogeneousComponent_same
  · rw [ht,map_sub,hw.face_zero (by decide),sub_zero,face_C_mul]
    rw [show face Exchange.inner (-2) (y K) = y K from
      (isWeightedHomogeneous_X K Exchange.inner 1).weightedHomogeneousComponent_same]

variable {T : Plane K} {e : ℕ}

theorem Frame.back (h : Frame e P a g) :
    Bound slope (light e P) e ∧ reindex slope e 1 (light e P) = P := by
  constructor
  · intro m hm
    have hh := (h.bounds hm).2.2.1
    rw [wt_dir]; omega
  · rw [P.as_sum,light,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hf := h.floor _ hm
    rw [reindex_monomial,reindex_monomial,wt_dir,idx_left,idx_right,
      Int.toNat_of_nonneg (sub_nonneg.mpr hf),wt_inward]
    rw [show ((e:ℤ)-((-↑e- -(1*m 0+1*m 1))*(-1)+↑(m 1)*1)).toNat = m 0 by omega,
      idx_eta]

theorem ExchangeData.heavy_bound [CharZero K] (h : ExchangeData e P T a g) :
    Bound (dir 3 1) (move T) (↑(7*e:ℕ)) := by
  let L : ℤ := ↑(7*e:ℕ)+(move T).totalDegree
  have hp : Bound ordinary (move T) L := (ordinary_bound _).mono (by unfold L; omega)
  apply (leading h.nz h.gm h.gd).bound hp
  have he : subst (liftX a g) (y K-liftX a g) (move T) = vertical (factor a g)^(2*e)*light e P := by
    rw [move,subst_subst,subst_x,map_add,subst_y,subst_x,sub_add_cancel]
    exact h.eqn
  have hg := factor_slope a h.gd
  obtain ⟨hb,hm⟩ := h.back
  have hl : ↑(2*e:ℕ)*(3:ℤ)+e ≤ L := by unfold L; omega
  rw [he,((hg.pow _).mul hb).reindex_raise hl,(hg.pow _).reindex_mul hb,
    hg.reindex_pow,hm,map_mul,map_pow,center,subst_x,map_mul]
  have hx : Bound Exchange.inner (x K) (-3) := bound_x K _
  apply ((hx.pow _).mul ((small _).mul h.heavy)).mono
  omega

end J2.TwoHundred.Seven
