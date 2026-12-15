module

public import J2.TwelveOrbit.Lift
public import J2.TwelveOrbit.Outer
public import J2.Approx.DoubleTerm

/-! # The elevenfold orbit forces a nonzero corner excluded by the reversed rim -/

@[expose] public section
noncomputable section
namespace J2.TwelveOrbit
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {D c m n i j l N : ℕ}

open Approx

omit [CharZero K] [IsAlgClosed K] in
theorem single (hs : Starts T n)
    (hb : Bound (inward ↑(7:ℕ) ↑(11:ℕ)) T (-((↑(7:ℕ):ℤ)*n)))
    (hn : n ≤ 11) (hz : n = 11 → entry T 7 0 = 0) :
    initialCol T 7 11 n = C ((border T).coeff n)*X^n := by
  rw [← hb.initial_top (by decide)]
  apply polynomial_single
  intro j hj
  rcases lt_or_gt_of_ne hj with h|h
  · by_cases he : n = 11 ∧ j = 0
    · obtain ⟨rfl,rfl⟩ := he
      rw [hb.initial_entry (by decide) (by decide : 11*7+7*0 = 7*11),hz rfl]
    exact hb.initial_gap (by decide) h.le (by omega)
  exact coeff_eq_zero_of_natDegree_lt ((hs.column_degree (by decide) (by decide) hb).trans_lt h)

omit [CharZero K] [IsAlgClosed K] in
theorem initial (d : K) : initialCol (balanced 2 d) 7 11 5 = X^5 := by
  have hs : Starts (balanced 2 d) 5 := by
    constructor
    · rw [border_balanced]; simp
    · rw [border_balanced,natTrailingDegree_X_pow]
  rw [single hs (weight d) (by decide) (by omega),border_balanced]
  simp

namespace Input
variable (h : Input P Q R f J a b) {d : K}
include h

theorem middle : (initialCol P 7 11 36).coeff 25 ≠ 0 := by
  obtain ⟨H,L,t,_,s,ho⟩ := h.split
  obtain ⟨_,hd,⟨α,hα,hp⟩,_⟩ := s.normalized t
  change initialCol P 7 11 36 = _ at hp
  have hl : L.natDegree = 1 := by have := ho.total; omega
  have hl' : L.coeff 1 ≠ 0 := by
    rw [← hl,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr ho.ne
  have hz : L.coeff 0 ≠ 0 := by rw [coeff_zero_eq_eval_zero]; exact ho.nz
  have he : GD.unitLeading (col H) = C (L.coeff 1)*X^12+C (L.coeff 0)*X := by
    conv_lhs => rw [ho.split,pow_one,eq_X_add_C_of_natDegree_le_one hl.le,map_add,map_mul,
      expand_C,expand_X,expand_C]
    ring
  have cub (u v : K) : (C u*X^12+C v*X)^3 = C (u^3)*X^36+C (3*u^2*v)*X^25+
      C (3*u*v^2)*X^14+C (v^3)*X^3 := by
    simp only [map_pow,map_mul,map_ofNat]
    ring
  rw [hp,he,cub,coeff_C_mul]
  simp only [coeff_add,coeff_C_mul_X_pow]
  norm_num [hα,hz,hl']

theorem forward (he : x K^8 ∣ (balanced 2 d)^6*P-T^6) (hz : entry T 7 0 = 0) : False := by
  obtain ⟨H,L,t,_⟩ := h.split
  have hp := h.start d
  have hw := h.weighted d
  obtain ⟨A,hA⟩ := he
  have hs := starts_pow hp hA (by decide) (by decide)
  have hb := hs.power_bound (a := 7) (b := 11) hp (by decide) (by decide) hw ⟨A,hA⟩
    (by decide) (by decide)
  have h₁ : initialCol ((balanced 2 d)^6*P) 7 11 66 = X^30 * initialCol P 7 11 36 := by
    rw [show (X^30:K[X]) = (X^5)^6 by rw [← pow_mul],← initial d]
    exact (congrArg border (((weight d).pow 6).reindex_mul t.first 1)).trans
      (by rw [(weight d).reindex_pow,map_mul,map_pow]; rfl)
  have hx := hw.initial_equal (a := 7) (b := 11) (hb.pow 6) ⟨A,hA⟩
    (by decide : 7*(6*11) < 11*8+7*(25+30))
  rw [h₁,coeff_X_pow_mul,hb.initial_power 6,single hs hb (by decide) (fun _ => hz),
    mul_pow,← pow_mul,← map_pow,coeff_C_mul_X_pow,ite_eq_right (by decide)] at hx
  exact h.middle hx

theorem clash (hl : Level (dir 1 1) P 48) (hw : Rim 24 P d) : False := by
  obtain ⟨S,hb,hs,he⟩ := h.lift hl d
  have hd : (X^11*(X-C a)*(X-C b)).natDegree = 13 := by
    rw [((monic_X_pow 11).mul (monic_X_sub_C a)).natDegree_mul (monic_X_sub_C b),
      (monic_X_pow 11).natDegree_mul (monic_X_sub_C a)]
    simp
  have ht : (border S).coeff 13 = 1 := by
    rw [hb,← hd]
    exact (((monic_X_pow 11).mul (monic_X_sub_C a)).mul (monic_X_sub_C b)).coeff_natDegree
  apply h.forward he
  exact balanced_corner (k := 2) (n := 6) (e := 4) (by decide) (by decide)
    hw hl h.table.monic hs ht he

end Input

theorem eighteenth (h : Branch P Q R z 72 3 4 56 16 4 1 8 3 12) : False := by
  obtain ⟨U,V,W,f,J,a,b,g⟩ := input h
  obtain ⟨Z,ht⟩ := table (n := 48*2) (monicQ g.toData) (by decide) (γ := 5)
    (by decide) g.table.second (Q := U^2) ((g.table.first.pow 2).mono (by decide))
  obtain ⟨A,B,T,d,q,hl,_,hw,_⟩ := rims g.toData (by rw [g.root]; decide)
    (by rw [g.root]; decide) ht (i := 16) rfl (g.nonzero ht)
  exact (show Input A B T f J a b from
    ⟨q,g.left_ne,g.right_ne,g.sep,g.root,g.one,g.two⟩).clash hl hw

end J2.TwelveOrbit
