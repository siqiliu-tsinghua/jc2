module

public import J2.Pair400.Model

/-! # 共同首修正唯一确定特征零的两个纯角 -/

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

theorem Marked.compare [CharP K 31] (hk : Marked k) (hl : Marked l ∨ Agree 31 l 1)
    (hk₀ : k.coeff 0 = 1) (hw : w ≠ 0 ∨ u ≠ 0)
    (he : Agree 10 (signal w u k) (signal w v l)) : Agree 31 k l := by
  have hv : w ≠ 0 ∨ v ≠ 0 := by
    by_contra! hh
    rw [hh.1,hh.2] at he
    exact (hw.resolve_left (not_ne_iff.mpr hh.1)) (signal_unit hk₀ he.symm)
  obtain ⟨m,n,a,b,hm,h⟩ := hk
  have hy := (beam_agree (h.symm.lower (by decide : 10 ≤ 31)) 5 20 w u).trans he
  rcases hl with ⟨r,s,c,d,hn,h'⟩|h'
  · have hi := hm.separate hn hw hv (hy.trans (beam_agree (h'.lower (by decide)) ..))
    rw [hi] at h
    exact h.trans h'.symm
  exact (hm.nonconstant hw hv (hy.trans (beam_agree (h'.lower (by decide)) ..))).elim

variable [CharZero K] [IsAlgClosed K]

theorem compatible [CharP E 31] (φ : A →+* E) (hk : Root k) (hl : Root l)
    (hm : ModelAt φ k a P) (hn : ModelAt φ l b Q) (hd : a/b ∈ A)
    (he : Agree 10 (tilt 1 u k) (tilt 1 v l)) : Agree 31 k l := by
  let x : A := ⟨a/b,hd⟩
  obtain ⟨hq,hq'⟩ := hn.stretch x
  rw [show A.subtype x = a/b from rfl,mul_div_cancel₀ _ hn.nz] at hq
  have ht := Good.agree_stretch he a
  change Agree 10 (Good.dilate a _) (Good.dilate a _) at ht
  rw [tilt_dilate,tilt_dilate] at ht
  have he' := ((beam_agree (hm.jet.lower (by decide : 10 ≤ 31)) _ _ _ _).trans ht).trans
    (beam_agree (hq.symm.lower (by decide)) _ _ _ _)
  have hp₀ := hk.head hm.jet
  have hq₀ := hl.head hq
  have unit {R : Polynomial A} (h : Head (R.map A.subtype)) : R.coeff 0 = 1 := by
    apply A.subtype_injective
    rw [← coeff_map,h.unit,map_one]
  obtain ⟨w,y,z,hw,hz⟩ := tilt_reduce (P := P) (u := a*u) (v := a*v) φ 1 (unit hq₀)
    (by rw [map_one]; exact he')
  rw [map_one,mul_one] at hz
  have eq := hm.active.compare hq' (by rw [coeff_map,unit hp₀,map_one]) hw hz
  obtain ⟨_,_,_,_,hr,hs⟩ := hm.active
  exact dilate_back hm.nz (hm.jet.symm.trans ((lift_equal hp₀ hq₀ he' eq hr hs).trans hq))

theorem Root.rigid (hk : Root k) (hl : Root l)
    (he : Agree 10 (tilt 1 u k) (tilt 1 v l)) : Agree 31 k l ∧ u = v := by
  obtain ⟨A,hA⟩ := Good.over_prime K (by decide : Nat.Prime 31)
  let B := IsLocalRing.ResidueField A
  let E := AlgebraicClosure B
  let φ := (algebraMap B E).comp (IsLocalRing.residue A)
  obtain ⟨a,P,hp⟩ := hk.model φ
  obtain ⟨b,Q,hq⟩ := hl.model φ
  have hh : Agree 31 k l := by
    rcases A.mem_or_inv_mem (a/b) with hd|hd
    · exact compatible φ hk hl hp hq hd he
    rw [inv_div] at hd
    exact (compatible φ hl hk hq hp hd he.symm).symm
  refine ⟨hh,?_⟩
  have hx := he.coeff (by decide : 0+1 < 10)
  rw [tilt,tilt,beam_succ,beam_succ,hk.unit,hl.unit,hh.coeff (by decide : 0+1 < 31)] at hx
  linear_combination 2*hx/9

theorem same {J' : K} (hp : Pure 3 4 f g J) (hp' : Pure 3 4 F G J')
    (hk : Jet 1 3 31 f k) (hl : Jet 1 3 31 F l)
    (he : Agree 10 (tilt 1 u k) (tilt 1 v l)) :
    f = F ∧ g = G ∧ J = J' ∧ u = v := by
  have h₁ : Root k := ⟨_,_,_,hp,hk⟩
  have h₂ : Root l := ⟨_,_,_,hp',hl⟩
  obtain ⟨h,hu⟩ := h₁.rigid h₂ he
  have hf := hk.congr.symm.trans ((h.pow 3).trans hl.congr)
  rw [pow_one,pow_one] at hf
  have hg := (hp.root hk).symm.trans ((h.pow 4).trans (hp'.root hl))
  have he₁ := short_equal hf (by rw [hp.df]; decide) (by rw [hp'.df]; decide)
  have he₂ := short_equal hg (by rw [hp.dg]; decide) (by rw [hp'.dg]; decide)
  exact ⟨he₁,he₂,by rw [hp.product,hp'.product,he₁,he₂],hu⟩

end J2.Pair400
