module

public import J2.Twenty345.Twins.Grid

/-! # Two derivative conditions on the polynomial of complementary sites -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Twins
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {w : ResidueField A} {B : Polynomial A} [CharP (ResidueField A) 5]

omit [CharP (ResidueField A) 5] in
theorem Grid.nonzero (g : Grid s x m z w) : (part s (red x) m 0).eval z ≠ 0 := by
  obtain ⟨a,ha⟩ := residue_surjective z
  have h := unit_outside (t := fibre s (red x) z) rfl ha
  rw [← residue_ne_zero_iff_isUnit,← eval_map_apply,sites_map,ha] at h
  change (ClockReduction.sites (s \ fibre s (red x) z) (red x)).eval z ≠ 0 at h
  rw [g.sites,eval_mul] at h
  exact right_ne_zero_of_mul h

theorem Grid.ends (g : Grid s x m z w) (h : Halves s x m u B) :
    let G := part s (red x) m 0
    (z-w)*(derivative G).eval z+G.eval z = 0 := by
  let G := part s (red x) m 0
  obtain ⟨y,a,d,i,j,f,ha⟩ := center h.patch h.scale rfl g.left
  obtain ⟨α,hα⟩ := residue_surjective ((derivative G).eval z/G.eval z)
  obtain ⟨β,hβ⟩ := residue_surjective ((z-w)⁻¹)
  have hz : (z-w) ≠ 0 := sub_ne_zero.mpr g.ne
  have hg : G.eval z ≠ 0 := g.nonzero
  have hv : Log (ClockReduction.sites (s \ fibre s (red x) z) x) a α := by
    rw [Log,sites_map,ha,hα]
    change (derivative (ClockReduction.sites _ (red x))).eval z = _ * (ClockReduction.sites _ (red x)).eval z
    rw [g.sites,derivative_mul,derivative_pow,CharP.cast_eq_zero _ 5,map_zero,zero_mul,zero_mul,
      zero_mul,zero_add,eval_mul,eval_mul]
    change _ * (derivative G).eval z = _ * (_ * G.eval z)
    field_simp
  have hw : Log (weighted (s \ fibre s (red x) z) x m) a β := by
    have hr : ((16:ℕ) : ResidueField A) = 1 := by
      have hh := CharP.cast_eq_zero (ResidueField A) 5
      norm_num at hh ⊢
      grind only
    rw [Log,g.weight,ha,hβ,derivative_pow,hr,map_one,one_mul,derivative_sub,derivative_X,
      derivative_C,sub_zero,mul_one,eval_pow,eval_sub,eval_X,eval_C,eval_pow,eval_sub,eval_X,eval_C]
    exact (inv_mul_cancel_left₀ hz ((z-w)^(16-1))).symm.trans (by ring_nf)
  have hh := equation h.patch f rfl ha h.law h.fixed h.scale hv hw
  rw [map_add,hα,hβ] at hh
  field_simp at hh
  unfold G at hh
  simpa only [mul_comm,zero_mul,mul_zero] using hh

theorem Halves_six (h : Halves s x m u B) (g : Grid s x m z w) : num s m 0 = 6 := by
  have hh := g.ends h
  have he := (g.swap h.shape).ends h
  dsimp only at hh he
  rcases h.extra with hg|hg|hg
  · rw [part_empty _ hg,derivative_one,eval_zero,eval_one,mul_zero,zero_add] at hh
    exact (one_ne_zero hh).elim
  · obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hg
    simp only [part,hj,sites,Finset.prod_singleton,derivative_sub,derivative_X,derivative_C,
      sub_zero,eval_one,mul_one,eval_sub,eval_X,eval_C] at he hh
    have := g.ne
    grind only
  exact hg

end J2.Twenty345.Twins
