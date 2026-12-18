module

public import J2.Eleven372.Angular

/-! # The third and fourth angular coefficients with their physical normalization -/

@[expose] public section
noncomputable section
namespace J2.Eleven372
open Polynomial Poles Residue
open scoped Classical

open IsLocalRing Good

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {A B f g l : K[X]} {u J : K}

namespace Angular

theorem corner (R : ValuationSubring K) [CharP (ResidueField R) 19]
    (h : Eleven.Corner f g) (hl : GD.Jet 1 3 5 f l) :
    ∃ m : ResidueField R, (m = 3 ∨ m = -1) ∧
      Red R (l.coeff 3^19/gap f g^3) m ∧ Red R (l.coeff 4^19/gap f g^4) (-3) := by
  let := closed_residue R
  obtain ⟨d,F,G,L,_,hF,hG,hm,n,hn,hh⟩ := h.integral R
  have hu (P : Polynomial R) (hp : P.coeff n = 1) : P.map (residue R) ≠ 1 := by
    intro he
    have h' := congrArg (fun p => coeff p n) he
    simp [hp,coeff_one,hn] at h'
  have hnz : F.map (residue R) ≠ 1 ∨ G.map (residue R) ≠ 1 ∨ L.map (residue R) ≠ 1 :=
    hh.imp (hu F) (Or.imp (hu G) (hu L))
  obtain ⟨a,ha,hs⟩ := (hm.map (residue R)).shapes hnz
  have hf : RedPoly R (Good.dilate d f) (F.map (residue R)) := ⟨F,hF,rfl⟩
  have hg : RedPoly R (Good.dilate d g) (G.map (residue R)) := ⟨G,hG,rfl⟩
  have hr : Red R (gap f g*d^19) (gap (F.map (residue R)) (G.map (residue R))) := by
    rw [← scale_gap]
    exact ((hf.pow 4).sub (hg.pow 3)).coeff 19
  rcases hs with ⟨hx,hy⟩|⟨hx,hy⟩
  · obtain ⟨h₁,h₃,h₄⟩ := first a ha
    rw [hx,hy,h₁] at hr
    rw [hx] at hf
    have he := jet_reduction hf hl (k := 7) (j := 1) rfl
    have hn' := neg_ne_zero.mpr (pow_ne_zero 19 ha)
    exact ⟨3,.inl rfl,h₃ ▸ ratio (he 3 (by decide)) hr hn',
      h₄ ▸ ratio (he 4 (by decide)) hr hn'⟩
  obtain ⟨h₁,h₃,h₄⟩ := second a ha
  rw [hx,hy,h₁] at hr
  rw [hx] at hf
  have he := jet_reduction hf hl (k := 15) (j := 2) rfl
  have hn' := pow_ne_zero 19 ha
  exact ⟨-1,.inr rfl,h₃ ▸ ratio (he 3 (by decide)) hr hn',
    h₄ ▸ ratio (he 4 (by decide)) hr hn'⟩

omit [IsAlgClosed K] in
theorem source (h : EndForm 3 4 11 4 A B u (4*J)) (hu : u ≠ 0)
    (hc : Eleven.Corner f g) (hf : GD.Reflected 4 33 A (u^3) f)
    (hg : GD.Reflected 4 44 B (u^4) g) :
    gap f g*u^7 = J/19 := by
  have he := hf.bracket hg (pow_ne_zero _ hu) (pow_ne_zero _ hu) (by decide)
    h.da.le h.db.le (by decide : 4*(3*11) = 3*(4*11)) (by decide : 4*19+1 = 3*11+4*11) h.eqn
  rw [GD.theta_eq] at he
  push_cast at he
  obtain ⟨L,hL,_,hs,_⟩ := hc.auxiliary
  rw [mul_right_comm 4] at he
  rw [he,mul_assoc] at hs
  have ht := congrArg (fun p => coeff p 19) hs
  rw [coeff_ofNat_mul,coeff_C_mul,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,hL,mul_one] at ht
  unfold gap
  field_simp at ht ⊢
  linear_combination ht

omit [IsAlgClosed K] in
theorem amplitude {d j : ℕ}
    (h : EndForm 3 4 11 4 A B u (4*J))
    (hc : Eleven.Corner f g) (hf : GD.Reflected 4 33 A (u^3) f)
    (hg : GD.Reflected 4 44 B (u^4) g) (hl : GD.Jet 1 3 5 f l)
    (hd : 0 < d) (hd' : d < 5) (he : 33+4*d = j+44+1) :
    Amplitude A (X^j*B) (u*l.coeff d) := by
  let V := X^j*B
  have hm : A.natDegree = 33 := h.da
  have hn : B ≠ 0 := by intro h';have := h.db;rw [h',natDegree_zero] at this;omega
  have hb : V.natDegree = j+44 := by
    unfold V;rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hn,natDegree_X_pow,h.db]
  have hr := natDegree_mod_lt V (show A.natDegree ≠ 0 by omega)
  have hv : A ∣ V-(V%A) := ⟨V/A,by linear_combination -(EuclideanDomain.mod_add_div V A)⟩
  refine ⟨V%A,hr,?_,hv⟩
  have hj := (hc.jet.lower (by omega : d+1 ≤ 19)).quotient (p := 1) (j := 1)
    (hl.lower hd') rfl
  simp only [pow_one] at hj
  have ht := hf.residue_coeff (hg.shift h.db.le j) hm hb (by decide) he (by decide) hd
    (R := V%A) ((degree_le_natDegree).trans_lt (by exact_mod_cast hr.trans_eq hm)) hv hj
  rw [← coeff_natDegree,hm,h.leadA,← ht]
  ring

end Angular

structure Marks (R : ValuationSubring K) (J u v w : K) : Prop where
  third : ∃ m : ResidueField R, (m = 3 ∨ m = -1) ∧ Red R (v^19*u^2/(J/19)^3) m
  fourth : Red R (w^19*u^9/(J/19)^4) (-3)

theorem marks (R : ValuationSubring K) [CharP (ResidueField R) 19]
    (h : EndForm 3 4 11 4 A B u (4*J)) (hu : u ≠ 0) (hj : J ≠ 0) :
    ∃ v w, Amplitude A B v ∧ Amplitude A (X^4*B) w ∧ Marks R J u v w := by
  obtain ⟨f,g,hc,hf,hg⟩ := Eleven.corner_of_end h hu (mul_ne_zero (by norm_num) hj)
  obtain ⟨l,hl⟩ := GD.jet_exists 1 5 (by decide : 0 < 3) hc.jet.base
  obtain ⟨m,hm,h₃,h₄⟩ := Angular.corner R hc hl
  have hs := Angular.source h hu hc hf hg
  have hn := left_ne_zero_of_mul (hs.trans_ne (div_ne_zero hj (by norm_num)))
  have hv := Angular.amplitude h hc hf hg hl (by decide : 0 < 3) (by decide) (j := 0) rfl
  rw [pow_zero,one_mul] at hv
  refine ⟨_,_,hv,Angular.amplitude h hc hf hg hl (by decide : 0 < 4) (by decide) rfl,
    ⟨m,hm,?_⟩,?_⟩
  · rw [← hs]
    convert h₃ using 1
    field_simp
  rw [← hs]
  convert h₄ using 1
  field_simp

end J2.Eleven372
