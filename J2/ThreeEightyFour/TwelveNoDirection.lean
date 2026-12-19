module

public import J2.ThreeEightyFour.TwelveQuartic
public import J2.ThreeEightyFour.TwelveLegendre

/-! # The four-point quartic excludes a nonzero quadratic direction -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

variable {A R : K[X]} {s : Finset K} {u : K → K} {c d e : K}

omit [IsAlgClosed K] in
set_option maxHeartbeats 2400000 in
theorem no_gap (hd : d ≠ 0)
    (h : Gaps (-3*d/7-3*e^2/16) (-6*d*e/35+e^3/8)
      (-24*d^2/245-9*d*e^2/140-3*e^4/64)) : False := by
  apply pow_ne_zero 15 hd
  linear_combination
    e*((-4929666431568494963846463125/2183505370529342882316288)*d^7 +
       (-2074197539603857383044003010875/943274320068676125160636416)*e^2*d^6 +
       (1362683273948570051240757582875/30184778242197636005140365312)*e^4*d^5 +
       (-77936635696539827963002285521875/482956451875162176082245844992)*e^6*d^4 +
       (-141821893756948072974788273338859375/556365832560186826846747213430784)*e^8*d^3 +
       (-54440321603156398701419528243328125/329698271146777378872146496847872)*e^10*d^2 +
       (-28463964788749494795708000002617578125/142429653135407827672767286638280704)*e^12*d +
       (-38761373483803497290772768678742578125/253208272240725026973808509579165696)*e^14)*h.first +
      ((3603000625/663552)*d^7 +
       (432438869161919482524921004375/19651548334764085940846592)*e^2*d^6 +
       (-738290865680570606210497917625/628849546712450750107090944)*e^4*d^5 +
       (132138506681455513609823451578125/181108669453185816030842191872)*e^6*d^4 +
       (-13680670019309470626107688459390625/5795477422501946112986950139904)*e^8*d^3 +
       (-321297211516278181344702402564921875/278182916280093413423373606715392)*e^10*d^2 +
       (-12726264276528525970882966102977734375/13352779981444483844321933122338816)*e^12*d +
       (-38761373483803497290772768678742578125/23738275522567971278794547773046784)*e^14)*h.second

omit [IsAlgClosed K] in
theorem legendre_shift (d e : K) :
    (legendre d e).comp (X+C (-e/4)) =
      depressed (-3*d/7-3*e^2/16) (-6*d*e/35+e^3/8)
        (-24*d^2/245-9*d*e^2/140-3*e^4/64) := by
  let t := -e/4
  let a := -3*d/7-3*e^2/16
  have he₃ : 4*t+e = 0 := by unfold t; ring
  have he₂ : 6*t^2+3*e*t+(-6*d/7) = 2*a := by unfold t a;ring
  have he₁ : 4*t^3+3*e*t^2+2*(-6*d/7)*t+(-3*d*e/5) = -6*d*e/35+e^3/8 := by unfold t;ring
  have he₀ : t^4+e*t^3+(-6*d/7)*t^2+(-3*d*e/5)*t+(3*d^2/35) =
      a^2 + (-24*d^2/245-9*d*e^2/140-3*e^4/64) := by unfold t a;ring
  have h₃ := congrArg (C : K →+* K[X]) he₃
  have h₂ := congrArg (C : K →+* K[X]) he₂
  have h₁ := congrArg (C : K →+* K[X]) he₁
  have h₀ := congrArg (C : K →+* K[X]) he₀
  simp only [map_add,map_mul,map_pow,map_ofNat,map_zero] at h₃ h₂ h₁ h₀
  simp only [legendre,depressed,add_comp,mul_comp,pow_comp,C_comp,X_comp,map_add]
  unfold t a at *
  linear_combination X^3*h₃+X^2*h₂+X*h₁+h₀

omit [CharZero K] [IsAlgClosed K] in
theorem shift_gap (h : (R^2-A^7).natDegree ≤ 11) (t : K) :
    ((R.comp (X+C t))^2-(A.comp (X+C t))^7).natDegree ≤ 11 := by
  rw [← pow_comp,← pow_comp,← sub_comp,natDegree_comp,natDegree_X_add_C,mul_one]
  exact h

omit [IsAlgClosed K] in
theorem Moments.five {B : K[X]} (h : Moments s B u 5) (hc : s.card = 4) (hd : B.natDegree ≤ 2)
    (hm : Model 4 (nodes s) 1 R c) : B = 0 := by
  by_contra hn
  obtain ⟨t,d,e,hd',he⟩ := h.quartic hc hd hn
  have ht := hm.gap
  rw [mul_one] at ht
  have hg := shift_gap (R := R) (A := nodes s) (by omega) t
  rw [he] at hg
  have hw := shift_gap hg (-e/4)
  rw [legendre_shift] at hw
  apply no_gap hd' (gaps _ hw)
  rw [natDegree_comp,natDegree_comp,natDegree_X_add_C,natDegree_X_add_C,hm.dr]

theorem Column.zero_direction {B : K[X]} (h : Column P Q f J) (a : Attached P Q)
    (hc : (group f 3).card = 4) (hi : n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7)
    (ho : OddGap P n) (hr : Flow n f (coeffX P n) B)
    (hd : B.natDegree ≤ if n ≤ 3 then 2 else 7) : B = 0 := by
  obtain ⟨R,c,hm⟩ := (h.four hc).2
  split at hd
  · obtain ⟨u,hu⟩ := h.moments a hc (m := 5) (by omega) ho hr
    exact hu.five hc hd hm
  obtain ⟨u,hu⟩ := h.moments a hc (m := 7) (by omega) ho hr
  exact hu.seven hc hd

theorem Column.next_pair (h : Column P Q f J) (a : Attached P Q)
    (hc : (group f 3).card = 4) (hi : n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7)
    (ho : OddGap P n) (hg : OddGap Q n) : OddGap P (n+2) ∧ OddGap Q (n+2) := by
  have hn : n%2 = 1 := by omega
  have hh : 2*coeffX Q n = 3*f*coeffX P n ∧
      ∃ R : K[X], R.natDegree ≤ (if n ≤ 3 then 2 else 7) ∧ Flow n f (coeffX P n) R := by
    rcases hi with rfl|rfl|hl
    · exact h.first_flow a
    · exact h.sharp_third a ho hg
    rw [ite_eq_right (by omega)]
    exact h.later a hc hl ho hg
  obtain ⟨ht,R,hd,hr⟩ := hh
  have he := h.zero_direction a hc hi ho hr hd
  have hv : (6-n:K[X]) ≠ 0 := by
    rw [show (6-n:K[X]) = C (6-n:K) by rw [map_sub,map_natCast,map_ofNat]]
    exact C_ne_zero.mpr (six_unit hn)
  have hp : coeffX P n = 0 := by
    unfold Flow at hr
    rw [he,mul_zero,map_zero,mul_zero,sub_zero] at hr
    exact (mul_eq_zero.mp hr).resolve_left hv
  rw [hp,mul_zero] at ht
  have hq := (mul_eq_zero.mp ht).resolve_left (by norm_num : (2:K[X]) ≠ 0)
  constructor
  · intro j hj hj'
    rcases show j = n ∨ j < n by omega with rfl|hj
    · exact hp
    exact ho _ hj hj'
  intro j hj hj'
  rcases show j = n ∨ j < n by omega with rfl|hj
  · exact hq
  exact hg _ hj hj'

theorem Column.odd_rows (h : Column P Q f J) (a : Attached P Q)
    (hc : (group f 3).card = 4) : OddGap P 9 ∧ OddGap Q 9 := by
  obtain ⟨h₁,g₁⟩ := h.next_pair a hc (n := 1) (by decide)
    (by intro i hi hi'; omega) (by intro i hi hi'; omega)
  obtain ⟨h₃,g₃⟩ := h.next_pair a hc (by decide) h₁ g₁
  obtain ⟨h₅,g₅⟩ := h.next_pair a hc (by decide) h₃ g₃
  exact h.next_pair a hc (by decide) h₅ g₅

end J2.ThreeEightyFour.Twelve
