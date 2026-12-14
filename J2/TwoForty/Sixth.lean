module

public import J2.TwoTen.Ten.Local
public import J2.Residue.ConjugatePair
public import J2.Residue.FifthSeries

/-! # The linear weight on the two fivefold descendants of the 30/12 crossing -/

@[expose] public section
noncomputable section
namespace J2.TwoForty
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q H G B R : Plane K} {z b J : K}

namespace Five
open TwoTen.Ten

open MvPolynomial in
theorem weight (z c d : K) :
    Bound (mixed 3 1) (cubicWeight z c d) 0 ∧
    MomentLead 1 2 1 (center z (reindex (mixed 3 1) 0 1 (cubicWeight z c d))) := by
  rw [cubicWeight,mul_sub]
  constructor
  · exact ((((((bound_x _ _).pow 3).mul (bound_y _ _)).mono (by decide)).sub
      ((((bound_x _ _).pow 3).mul (bound_C _ _)).mono (by decide))).sub
        (((bound_x _ _).C_mul _).mono (by decide))).sub (bound_C _ _)
  have ht : center z (reindex (mixed 3 1) 0 1
      (x K^3*y K-x K^3*MvPolynomial.C c-MvPolynomial.C d*x K-MvPolynomial.C z)) =
      y K-MvPolynomial.C c*x K^3-MvPolynomial.C d*x K := by
    rw [show x K^3*y K = monomial (idx 3 1) 1 by simp [monomial_pair],
      show x K^3*MvPolynomial.C c = monomial (idx 3 0) c by simp [monomial_pair,mul_comm],
      show MvPolynomial.C d*x K = monomial (idx 1 0) d by simp [monomial_pair]]
    simp only [map_sub,reindex_term,reindex_C]
    norm_num [wt_idx,center,monomial_pair]
    ring
  rw [ht]
  constructor
  · exact (((bound_y _ _).mono (by decide)).sub
      ((((bound_x _ _).pow 3).C_mul _).mono (by decide))).sub
        (((bound_x _ _).C_mul _).mono (by decide))
  rw [initialCol,show y K = monomial (idx 0 1) 1 by simp [monomial_pair],
    show MvPolynomial.C c*x K^3 = monomial (idx 3 0) c by simp [monomial_pair],
    show MvPolynomial.C d*x K = monomial (idx 1 0) d by simp [monomial_pair]]
  simp only [map_sub,reindex_term]
  norm_num [wt_idx]

variable [CharZero K] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem children (h : Stage P Q z b) (hz : z ≠ 0) (hg : MomentLead 1 2 1 G)
    (hv : Value Q (G*P^2) 50 100 7 0) : False := by
  obtain ⟨hw,hχ⟩ := hv.next_weight (u := 1) (F := 1) (j := 2) (M := 40)
    (by decide) h.tie.ap h.tie.bp h.tie.second h.tie.first hg.1 rfl (by decide)
  have he : border (right Q) = C ((z^2)^5)*((X-C b)^25*(X-C (-b))^25) := by
    rw [h.second,pair,mul_pow (C (z^2)),← pow_mul,mul_pow,← map_pow,map_neg,sub_neg_eq_add]
  have ht := hw.conjugate_zero (m := 25) (by decide) (by decide)
    (pow_ne_zero 5 (pow_ne_zero 2 hz)) h.nz he (h.tie.second.focus_character
      (by decide) (by decide) (by decide)) (hχ (by decide) (by decide)) (by decide)
  obtain ⟨u,L,hu,hL,hh⟩ := h.form hz (a := b) (.inl rfl)
  have t := h.term b (.inl rfl)
  have hn : (border (Cluster.focus 1 2 1 G)).eval b ≠ 0 := by
    change (initialCol G 1 2 1).eval b ≠ 0
    rw [hg.2,pow_one,eval_X]
    exact h.nz
  obtain ⟨D,hd,hr,hdiv⟩ := ht.unit_leading hn (by decide)
    t.ap t.bp t.second t.first rfl (by decide) hh.db
  exact Angle.pole hh hu hL hd hr hdiv

theorem column (h : Face 3 5 6 2 12 P Q (X^2*(X-C z)^10) J)
    (hz : z ≠ 0) (hg : MomentLead 1 2 1 (center z G))
    (hw : Piece Q (G*P^2) B R 60 100) (he : entry R 7 59 = 0) : False := by
  have hc := h.translate z
  rw [mul_comp,pow_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,mul_comm] at hc
  obtain ⟨b,hs⟩ := stage_face hc hz
  have hi : AtIndex Q (G*P^2) (50+10) 100 7 0 := ⟨_,_,hw,he⟩
  have hj : PowerSource Q (G*P^2) 30 36 2 := ⟨P,18,2,dvd_mul_left _ _,rfl,h.source.swap⟩
  have hb : border Q = C (1:K)*((X-C z)^50*(X-C 0)^10) := by
    rw [h.second,map_one,one_mul,map_zero,sub_zero,mul_pow,← pow_mul,← pow_mul,mul_comm]
  have hv := hi.only (by decide) (by decide) (by decide) one_ne_zero hz hb hj
    (by decide) (by decide)
  rw [map_mul,map_pow] at hv
  exact children hs hz hg hv

end Five

theorem sixth [CharZero K] [IsAlgClosed K]
    (h : Routed P Q H z 3 5 36 12 30 12 3 1 6 2 10 ⟨30,3,[]⟩) : False := by
  obtain ⟨T,δ,hh,hs,hw⟩ := fifth_input (b := 12) h (by decide)
    (by decide +kernel) (by decide +kernel)
  obtain ⟨U,V,B,W,J,d,hf,hp,_,hv,_⟩ := fifth_series h.toBranch hh hs hw (z^3)
    (by decide : 0 < 2) (fun d => (Five.weight _ δ d).1) (F := 36) rfl (e := 9) rfl
    (by decide : 7 < 100) (by decide)
  obtain ⟨L,κ,ho,hz,hm⟩ := h.toBranch.support
  rw [show (Sieve.Edge.mk 30 12 3 1 6 2 10).positive 3 5 = [(0,[10])] by decide +kernel,
    List.mem_singleton,Prod.mk.injEq] at hm
  have hd : L.natDegree = 10 := by rw [← Opposite.masses_total,hm.2]; rfl
  have hn := pow_ne_zero 3 h.root_ne
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = 2 := by
    rw [GD.unit_order h.col_ne,h.toBranch.column_mass ho,hd]
  have ht : (GD.unitLeading (col H)).rootMultiplicity (z^3) = 10 := by
    rw [GD.unit_order h.col_ne,h.toBranch.orbit_order ho hn,pow_one,hz]
  rw [two_roots hf.monic hn hf.degree h₀ ht] at hf
  exact Five.column hf hn (Five.weight (z^3) δ d).2 hp hv

end J2.TwoForty
