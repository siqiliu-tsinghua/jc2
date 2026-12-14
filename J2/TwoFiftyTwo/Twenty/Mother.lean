module

public import J2.TwoFiftyTwo.Twenty.Point
public import J2.GD.Positive.Positions

/-! # Compressing the degree-twenty clock to two cubic polynomials -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Twenty
open Polynomial Opposite GD

variable {K : Type*} [Field K] {B c θ : K} {L M R S T : Polynomial K}

theorem Mother.radical (h : Mother L B) (he : L = (X-C B)^7*M)
    (hm : M.Monic) (hd : M.natDegree = 3) : GD.rad L = (X-C B)*M := by
  classical
  have hh := congrArg List.length h.masses
  rw [Opposite.masses,List.length_insertionSort,List.length_map,Finset.length_toList,← GD.rad_degree] at hh
  have hg : GD.rad L ∣ (X-C B)*M := by
    apply GD.rad_dvd h.monic.ne_zero
    intro z hz
    simpa [he,IsRoot] using hz
  symm
  exact eq_of_monic_of_dvd_of_natDegree_le (GD.rad_monic _) ((monic_X_sub_C B).mul hm)
    hg (by rw [natDegree_mul (X_sub_C_ne_zero B) hm.ne_zero,natDegree_X_sub_C,hd,hh]; decide)

variable [CharZero K]

theorem Mother.odd (h : Mother L B) :
    ∃ R c, R.natDegree ≤ 7 ∧ Clock 3 4 (expand K 2 L) (X*expand K 2 R) c := by
  obtain ⟨S,c,hc⟩ := h.clock
  have ho : Orbits (expand K 2 L) L 2 0 := ⟨by decide,h.zero,by simp⟩
  have hn : 0 < L.natDegree := by rw [h.degree]; decide
  obtain ⟨κ,hκ⟩ := orbit_part_exists (m := 3) (n := 4) (k := 7) ho (by decide) hn (by decide)
    (by rw [ho.total,h.degree])
  obtain ⟨a,_,ha⟩ := Part.scalar hκ (by decide) hc.source
  obtain ⟨b,hs⟩ := Part.form hκ (ho.centered (by decide) hn) hc ha
  refine ⟨C a+C b*κ,c,?_,?_⟩
  · exact (natDegree_add_le ..).trans (max_le (by simp) ((natDegree_C_mul_le ..).trans_eq
      (hκ.data ho.pp).2))
  rw [map_add,map_mul,expand_C,expand_C,mul_add,mul_comm X (C a),mul_left_comm X (C b),← hs]
  exact hc

omit [CharZero K] in
theorem shrink (h : Clock 3 4 (expand K 2 L) (X*expand K 2 R) c) :
    6*X*R*derivative L-4*L*(R+2*X*derivative R) = C c*L := by
  apply expand_injective (by decide : 0 < 2)
  have he := h.eqn
  rw [derivative_mul,derivative_X,derivative_expand,derivative_expand] at he
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at he
  simp only [map_sub,map_add,map_mul,expand_X,expand_C,map_ofNat]
  linear_combination he

theorem radical_divides [IsAlgClosed K]
    (h : Clock 3 4 (expand K 2 L) (X*expand K 2 R) c) (hz : L.eval 0 ≠ 0)
    (hn : L ≠ 0) : GD.rad L ∣ R := by
  apply GD.rad_dvd hn
  intro z he
  have hne : z ≠ 0 := by rintro rfl; exact hz he
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)
  have hx' : x ≠ 0 := by rintro rfl; simp [hne.symm] at hx
  have hh := (h.at_root (z := x) (by rw [IsRoot,expand_eval,hx]; exact he)).1
  rw [IsRoot,eval_mul,eval_X,expand_eval,hx] at hh
  exact (mul_eq_zero.mp hh).resolve_left hx'

def op (B : K) (M T : Polynomial K) :=
  (15*X+2*C B)*M*T-X*(X-C B)*derivative M*T-4*X*(X-C B)*M*derivative T

omit [CharZero K] in
theorem remove (he : L = (X-C B)^7*M) (hr : R = (X-C B)*M*T)
    (hn : L ≠ 0) (hc : 6*X*R*derivative L-4*L*(R+2*X*derivative R) = C c*L) :
    2*op B M T = C c := by
  apply mul_right_cancel₀ hn
  rw [he,hr,derivative_mul,derivative_mul,derivative_mul,derivative_pow,
    derivative_X_sub_C] at hc
  rw [he,op]
  norm_num [map_ofNat] at hc
  linear_combination hc

theorem Mother.compressed [IsAlgClosed K] (h : Mother L B) (he : L = (X-C B)^7*M)
    (hm : M.Monic) (hd : M.natDegree = 3) :
    ∃ T c, T.natDegree ≤ 3 ∧ c ≠ 0 ∧ 2*op B M T = C c := by
  obtain ⟨R,c,hr,hc⟩ := h.odd
  have hu := radical_divides hc h.zero h.monic.ne_zero
  rw [h.radical he hm hd] at hu
  obtain ⟨T,ht⟩ := hu
  have ht' : T ≠ 0 := fun hz => hc.nonzero (by rw [ht,hz,mul_zero,map_zero,mul_zero])
  rw [ht,natDegree_mul ((monic_X_sub_C B).mul hm).ne_zero ht',
    natDegree_mul (X_sub_C_ne_zero _) hm.ne_zero,natDegree_X_sub_C,hd] at hr
  exact ⟨T,c,by omega,hc.source,remove he ht h.monic.ne_zero (shrink hc)⟩

end J2.TwoFiftyTwo.Twenty
