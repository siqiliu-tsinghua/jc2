module

public import J2.Fourteen.Roots
public import J2.Good.IntegralJet
public import J2.Good.Closed

/-! # An integral fourth root shared by the angle and the next variation -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial Good GD IsLocalRing

variable {K E R : Type*} [Field K] [Field E] [CommRing R]
    {f g l : K[X]} {a b c d t u v J : K} {i j n : ℕ}

structure Stem (F G W : R[X]) : Prop where
  unit : W.coeff 0 = 1
  degree₁ : F.natDegree ≤ 11
  degree₂ : G.natDegree ≤ 14
  fourth : Agree 25 (W^4) F
  fifth : Agree 25 (W^5) G

variable {F G W : R[X]}

theorem Stem.map {S : Type*} [CommRing S] (φ : R →+* S) (h : Stem F G W) :
    Stem (F.map φ) (G.map φ) (W.map φ) := by
  refine ⟨by rw [coeff_map,h.unit,map_one],natDegree_map_le.trans h.degree₁,
    natDegree_map_le.trans h.degree₂,?_,?_⟩
  · rw [← Polynomial.map_pow]
    exact h.fourth.map φ
  rw [← Polynomial.map_pow]
  exact h.fifth.map φ

theorem Stem.jet (h : Stem f g l) : Jet 1 4 25 f l := by
  have hz := h.fourth.coeff (i := 0) (by decide)
  refine ⟨by decide,?_,?_,?_⟩
  · rw [← coeff_zero_eq_eval_zero,← hz,coeff_zero_eq_eval_zero,eval_pow,
      ← coeff_zero_eq_eval_zero,h.unit,one_pow]
  · rw [← coeff_zero_eq_eval_zero,h.unit]
  rw [pow_one]
  exact h.fourth

theorem Angle.stem [CharZero K] (φ : R →+* K) (hi : Function.Injective φ)
    (h : Angle (F.map φ) (G.map φ) J) : ∃ W, Stem F G W := by
  have hf : F.coeff 0 = 1 := hi (by rw [← coeff_map,h.first,map_one])
  obtain ⟨w,hw⟩ := quotient_jet hf 25 G
  have hu := hw.map φ
  rw [Polynomial.map_mul] at hu
  have hy : (F.map φ).eval 0 = 1 := by rw [← coeff_zero_eq_eval_zero,h.first]
  have hg : (G.map φ).eval 0 = 1 := by rw [← coeff_zero_eq_eval_zero,h.second]
  have ht : Jet 5 4 25 (F.map φ) (G.map φ) :=
    (jet_iff (by decide) hy hg).mpr (by rw [h.law]; exact dvd_mul_left _ _)
  have hx : Agree 25 (w^4) F := by
    apply Agree.of_map φ hi
    rw [Polynomial.map_pow]
    have hd := (hu.pow 4).trans ht.congr
    rw [Agree,mul_pow,pow_succ' _ 4,← sub_mul,mul_comm (_ - _),
      xpow_cancel (by rw [eval_pow,hy,one_pow]; exact one_ne_zero)] at hd
    exact hd
  have hz := hu.coeff (i := 0) (by decide)
  rw [coeff_zero_eq_eval_zero,eval_mul,hy,mul_one,← coeff_zero_eq_eval_zero,
    coeff_map,h.second] at hz
  refine ⟨w,hi (by rwa [map_one]),?_,?_,hx,?_⟩
  · rw [← natDegree_map_eq_of_injective hi]; exact h.fd
  · rw [← natDegree_map_eq_of_injective hi]; exact h.gd
  rw [pow_succ']
  exact ((Agree.refl _).mul hx).trans hw

theorem Stem.depth [Nontrivial R] [CharP E 5] (φ : R →+* E)
    (h : Stem F G W) (hm : Mark (F.map φ)) :
    φ (W.coeff 5) ≠ 0 ∧ ∃ d : R, φ d ≠ 0 ∧ W.coeff 3 ^ 5 = 5*d := by
  obtain ⟨U,du,hu,he⟩ := delta W
  have hh := h.map φ
  obtain ⟨h₅,hv⟩ := hm.units hh.jet.value (hh.fourth.lower (by decide))
    (natDegree_map_le.trans du) (hu.map φ)
  rw [coeff_map] at h₅
  rw [h.fifth.coeff (by decide),coeff_eq_zero_of_natDegree_lt (h.degree₂.trans_lt (by decide))] at he
  refine ⟨h₅,-(cross U (W-U)).coeff 15,?_,?_⟩
  · rw [map_neg,neg_ne_zero,← coeff_map,cross_map,Polynomial.map_sub]
    exact hv
  linear_combination -he

variable [CharZero K] [IsAlgClosed K] (O : ValuationSubring K)
local notation "red" => residue O
theorem Angle.base [CharP (ResidueField O) 5] (h : Angle f g J) :
    ∃ (a b : K) (F G W : O[X]), a ≠ 0 ∧ b ≠ 0 ∧ F.map O.subtype = dilate b (dilate a f) ∧
      G.map O.subtype = dilate b (dilate a g) ∧ Stem F G W ∧ Mark (F.map red) := by
  let := closed_residue O
  obtain ⟨a,F,G,l,t,ha,hF,hG,hm,hv⟩ := h.normalize red
  obtain ⟨b,hb,hb'⟩ := (hm.digits red hv).classify
  obtain ⟨x,hx⟩ := residue_surjective b
  have hn : O.subtype x ≠ 0 := by
    intro he
    rw [← map_zero O.subtype] at he
    exact hb (hx.symm.trans (by rw [O.subtype_injective he,map_zero]))
  have hf : (stretch x F).map O.subtype = dilate (O.subtype x) (dilate a f) :=
    by rw [stretch_map,hF]
  have hg : (stretch x G).map O.subtype = dilate (O.subtype x) (dilate a g) :=
    by rw [stretch_map,hG]
  have hh := (h.change ha).change hn
  rw [← hf,← hg] at hh
  obtain ⟨W,hW⟩ := hh.stem O.subtype O.subtype_injective
  exact ⟨_,_,_,_,W,ha,hn,hf,hg,hW,by rw [stretch_map,hx]; exact hb'⟩

theorem Angle.nonzero (h : Angle f g J) (hj : Jet 1 4 n f l) (hi : i < n) (hs : i = 3 ∨ i = 5) :
    l.coeff i ≠ 0 := by
  obtain ⟨A,hA⟩ := over_prime K (by decide : Nat.Prime 5)
  obtain ⟨a,b,F,G,W,_,_,hF,_,hw,hm⟩ := h.base A
  obtain ⟨h₅,d,hd,he⟩ := hw.depth (residue A) hm
  have hn : W.coeff i ≠ 0 := by
    rcases hs with rfl|rfl
    · have hd' : d ≠ 0 := fun h₀ => hd (by rw [h₀,map_zero])
      intro he'
      rw [he',zero_pow (by decide : 5 ≠ 0)] at he
      exact mul_ne_zero (by norm_num : (5:A) ≠ 0) hd' he.symm
    · exact fun h₀ => h₅ (by rw [h₀,map_zero])
  have hu := jet_dilate (jet_dilate hj a) b
  rw [← hF] at hu
  have ht := (hu.lower (show i+1 ≤ n by omega)).unique
    ((hw.map A.subtype).jet.lower (by omega)) i (Nat.lt_succ_self _)
  intro h₀
  rw [coeff_dilate,coeff_dilate,h₀,zero_mul,zero_mul,coeff_map,← map_zero A.subtype] at ht
  exact hn (A.subtype_injective ht.symm)

theorem third (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : Third K :=
  fun _ _ _ h _ hj => h.nonzero hj (by decide) (.inl rfl)

end J2.Fourteen
