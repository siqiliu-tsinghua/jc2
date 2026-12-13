module

public import J2.TwoTwenty.Dilation
public import J2.TwoTwenty.Mixed
public import J2.Good.IntegralJet

/-! # A simultaneous integral model of both pure rows and their primitive root -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial

variable {K : Type*} [Field K] {A : ValuationSubring K}
  {F G U : Polynomial A} {f g k : Polynomial K} {p : Coords K} {J d : K}

structure Model (A : ValuationSubring K) (F G U : Polynomial A) : Prop where
  df : F.natDegree ≤ 13
  dg : G.natDegree ≤ 18
  unit : U.coeff 0 = 1
  three : GD.Agree 31 (U^3) F
  four : GD.Agree 31 (U^4) G
  rows : ∃ p : Coords K, p.active ∧
    System (3/13) (9/2) (U.map A.subtype).coeff ((U.map A.subtype)^5).coeff p

theorem System.variable_change {n v : K}
    (hs : System n v k.coeff (k^5).coeff p) (hd : d ≠ 0) :
    System n v (Good.dilate d k).coeff ((Good.dilate d k)^5).coeff (p.turn d) := by
  refine (hs.turn hd).congr (fun i _ => (Good.coeff_dilate ..).symm) ?_
  intro i _ _
  rw [← map_pow,Good.coeff_dilate,weights]

theorem Model.stretch (hm : Model A F G U) {a : A} (ha : a ≠ 0) :
    Model A (Good.stretch a F) (Good.stretch a G) (Good.stretch a U) := by
  refine ⟨(Good.stretch_degree ..).trans hm.df,(Good.stretch_degree ..).trans hm.dg,
    by rw [Good.stretch_coeff,hm.unit,pow_zero,mul_one],?_,?_,?_⟩
  · rw [← map_pow]
    exact Good.agree_stretch hm.three a
  · rw [← map_pow]
    exact Good.agree_stretch hm.four a
  obtain ⟨p,hp,hs⟩ := hm.rows
  have hn : A.subtype a ≠ 0 := (map_ne_zero_iff A.subtype A.subtype_injective).mpr ha
  rw [Good.stretch_map]
  exact ⟨_,hp.turn hn,hs.variable_change hn⟩

theorem Pure.integral [CharZero K] (hp : Pure 3 4 f g J) (hk : GD.Jet 1 3 31 f k)
    (hs : System (3/13) (9/2) k.coeff (k^5).coeff p) (hc : p.active)
    (hd : d ≠ 0) (hF : F.map A.subtype = Good.dilate d f)
    (hG : G.map A.subtype = Good.dilate d g) : ∃ U, Model A F G U := by
  have hf : F.coeff 0 = 1 := by
    apply A.subtype_injective
    rw [← coeff_map,hF,Good.coeff_dilate,hp.f0,pow_zero,one_mul,map_one]
  have hd₁ : F.natDegree ≤ 13 := by
    rw [← natDegree_map_eq_of_injective A.subtype_injective,hF]
    exact (Good.dilate_degree ..).trans hp.df.le
  have hd₂ : G.natDegree ≤ 18 := by
    rw [← natDegree_map_eq_of_injective A.subtype_injective,hG]
    exact (Good.dilate_degree ..).trans hp.dg.le
  have hq : GD.Agree 31 (Good.dilate d k*F.map A.subtype) (G.map A.subtype) := by
    rw [hF,hG,← map_mul]
    exact Good.agree_stretch (hp.fifth hk).1 d
  obtain ⟨U,hU⟩ := Good.integral_jet A.subtype hf hq
  refine ⟨U,hd₁,hd₂,?_,?_,?_,_,hc.turn hd,(hs.variable_change hd).congr ?_ ?_⟩
  · apply A.subtype_injective
    rw [← coeff_map,hU.coeff (by decide),Good.coeff_dilate,coeff_zero_eq_eval_zero,
      hk.value,pow_zero,mul_one,map_one]
  · apply GD.Agree.of_map A.subtype A.subtype_injective
    rw [Polynomial.map_pow,hF]
    apply (hU.pow 3).trans
    rw [← map_pow]
    have he := hk.congr
    rw [pow_one] at he
    exact Good.agree_stretch he d
  · apply GD.Agree.of_map A.subtype A.subtype_injective
    rw [Polynomial.map_pow,hG]
    apply (hU.pow 4).trans
    rw [← map_pow]
    exact Good.agree_stretch (hp.root hk) d
  · exact fun i hi => (hU.coeff (by omega : i < 31)).symm
  · exact fun _ _ hi => ((hU.pow 5).coeff hi).symm

theorem Model.f0 (hm : Model A F G U) : F.coeff 0 = 1 := by
  rw [← hm.three.coeff (by decide : 0 < 31),coeff_zero_eq_eval_zero,eval_pow,
    ← coeff_zero_eq_eval_zero,hm.unit,one_pow]

theorem Model.g0 (hm : Model A F G U) : G.coeff 0 = 1 := by
  rw [← hm.four.coeff (by decide : 0 < 31),coeff_zero_eq_eval_zero,eval_pow,
    ← coeff_zero_eq_eval_zero,hm.unit,one_pow]

theorem Model.balance (hm : Model A F G U) : GD.Agree 31 (G^3) (F^4) := by
  apply (hm.four.symm.pow 3).trans
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  exact hm.three.pow 4

theorem Model.fifth (hm : Model A F G U) : GD.Agree 31 (U^5*F) (G^2) := by
  apply ((GD.Agree.refl _).mul hm.three.symm).trans
  rw [← pow_add,show 5+3 = 4*2 by rfl,pow_mul]
  exact hm.four.pow 2

theorem branch_model [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}
    (h : Branch P Q H z 55 3 4 45 10 5 1 5 4 9)
    {E : Type*} [Field E] [CharP E 31] [IsAlgClosed E] (φ : A →+* E) :
    ∃ F G U, Model A F G U ∧ Candidate (F.map φ) := by
  obtain ⟨f,g,k,J,a,c,l,B,w,hp,hk,hs⟩ := finite_system h (by decide)
  obtain ⟨d,F,G,t,hd,hF,hG,ht⟩ := hp.reduce φ
  obtain ⟨U,hu⟩ := hp.integral hk hs (Or.inl one_ne_zero) hd hF hG
  exact ⟨F,G,U,hu,ht.candidates⟩

end J2.TwoTwenty
