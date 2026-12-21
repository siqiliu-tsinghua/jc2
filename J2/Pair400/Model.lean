module

public import J2.Pair400.Lift

/-! # 两处纯角的公共尺度与非退化约化 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial TwoTwenty
open scoped Classical

variable {K : Type*} [Field K] {a b c d e u v w t z J : K}
    {f g k l F G H I U V W Z : K[X]} {i j r s m n N : ℕ}

open GD
variable {E : Type*} [Field E] {A : ValuationSubring K} {P Q R S : Polynomial A}
    {φ : A →+* E}

def Root (k : K[X]) := ∃ f g J, Pure 3 4 f g J ∧ Jet 1 3 31 f k

def Marked (k : K[X]) := ∃ m n a b, Mark K m n a b ∧ Agree 31 k (bin m n a b)

structure ModelAt (φ : A →+* E) (k : K[X]) (a : K) (P : Polynomial A) : Prop where
  nz : a ≠ 0
  jet : Agree 31 (P.map A.subtype) (Good.dilate a k)
  active : Marked (P.map φ)

theorem Root.unit (h : Root k) : k.coeff 0 = 1 := by
  obtain ⟨_,_,_,_,hk⟩ := h
  rw [coeff_zero_eq_eval_zero,hk.value]

theorem Root.head [CharZero K] (h : Root k)
    (hh : Agree 31 f (Good.dilate a k)) : Head f := by
  obtain ⟨l,g,J,hp,hk⟩ := h
  have h₁ := hk.congr
  rw [pow_one] at h₁
  refine ⟨?_,Gap.degree (g := Good.dilate a l) ?_ ((Good.dilate_degree ..).trans hp.df.le),
    Gap.degree (g := Good.dilate a g) ?_ ((Good.dilate_degree ..).trans hp.dg.le)⟩
  · rw [hh.coeff (by decide),Good.coeff_dilate,coeff_zero_eq_eval_zero,hk.value,pow_zero,mul_one]
  · apply (hh.pow 3).trans
    rw [← map_pow]
    exact Good.agree_stretch h₁ a
  apply (hh.pow 4).trans
  rw [← map_pow]
  exact Good.agree_stretch (hp.root hk) a

theorem Root.model [CharZero K] [IsAlgClosed K] [CharP E 31] [IsAlgClosed E]
    (h : Root k) (φ : A →+* E) : ∃ a P, ModelAt φ k a P := by
  obtain ⟨f,g,J,hp,hk⟩ := h
  obtain ⟨a,F,G,l,ha,hf,hg,hs⟩ := hp.reduce φ
  have h₀ : F.coeff 0 = 1 := by
    apply A.subtype_injective
    rw [← coeff_map,hf,Good.coeff_dilate,hp.f0,pow_zero,mul_one,map_one]
  have he : Agree 31 (Good.dilate a k*F.map A.subtype) (G.map A.subtype) := by
    rw [hf,hg,← map_mul]
    exact Good.agree_stretch (hp.fifth hk).1 a
  obtain ⟨P,hP⟩ := Good.integral_jet A.subtype h₀ he
  have hu : P.coeff 0 = 1 := by
    apply A.subtype_injective
    rw [← coeff_map,hP.coeff (by decide),Good.coeff_dilate,coeff_zero_eq_eval_zero,
      hk.value,pow_zero,mul_one,map_one]
  have ht : Agree 31 (P^3) F := by
    apply Agree.of_map A.subtype A.subtype_injective
    rw [Polynomial.map_pow,hf]
    apply (hP.pow 3).trans
    rw [← map_pow]
    have h₁ := hk.congr
    rw [pow_one] at h₁
    exact Good.agree_stretch h₁ a
  refine ⟨a,P,ha,hP,mark hs (by rw [coeff_map,hu,map_one]) ?_⟩
  rw [← Polynomial.map_pow]
  exact ht.map φ

theorem ModelAt.stretch (h : ModelAt φ k a P) (x : A) :
    Agree 31 ((Good.stretch x P).map A.subtype) (Good.dilate (a*A.subtype x) k) ∧
    (Marked ((Good.stretch x P).map φ) ∨ Agree 31 ((Good.stretch x P).map φ) 1) := by
  rw [Good.stretch_map,Good.stretch_map]
  constructor
  · refine Agree.of_coeff fun i hi => ?_
    rw [Good.coeff_dilate,Good.coeff_dilate,h.jet.coeff hi,Good.coeff_dilate,mul_pow,mul_assoc]
  obtain ⟨m,n,b,c,hm,hk⟩ := h.active
  have hh := Good.agree_stretch hk (φ x)
  change Agree 31 (Good.dilate (φ x) _) (Good.dilate (φ x) _) at hh
  rw [bin_scale] at hh
  by_cases hx : φ x = 0
  · right
    simpa only [hx,mul_zero,bin,Good.linear,map_zero,zero_mul,add_zero,one_pow,one_mul] using hh
  exact .inl ⟨_,_,_,_,hm.scale hx,hh⟩

theorem dilate_back (ha : a ≠ 0) (h : Agree 31 (Good.dilate a k) (Good.dilate a l)) :
    Agree 31 k l := by
  refine Agree.of_coeff fun i hi => ?_
  have hh := h.coeff hi
  rw [Good.coeff_dilate,Good.coeff_dilate] at hh
  exact mul_right_cancel₀ (pow_ne_zero i ha) hh

end J2.Pair400
