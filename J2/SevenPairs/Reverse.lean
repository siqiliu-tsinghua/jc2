module

public import J2.SevenPairs.Interpolation
public import J2.GD.Reflection
public import J2.GD.Positive.Simple

/-! # Reversal, removal of the twofold spacing and cubic congruence -/

@[expose] public section
noncomputable section
namespace J2.SevenPairs
open Polynomial Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {k D c m n i j l N : ℕ}

open Approx

open GD

def Compatible (f g : K[X]) : Prop :=
  ∃ (E : K[X]) (v : K), E.natDegree ≤ 3 ∧ v ≠ 0 ∧ f ∣ C v*g-E^3

structure Model (f g : K[X]) : Prop where
  f0 : f.coeff 0 = 1
  g0 : g.coeff 0 = 1
  df : f.natDegree = 7
  dg : g.natDegree = 10
  source : ∃ c : K, c ≠ 0 ∧ theta 3 2 f g = C c*X^17
  cube : Compatible f g

omit [CharZero K] [IsAlgClosed K] in
theorem compress {p : K[X]} (hd : p.natDegree ≤ n) (hs : Supported 2 n p) (hn : n = 2*m+1) :
    ∃ E : K[X], E.natDegree ≤ m ∧ reflect n p = expand K 2 E := by
  have ht : (reflect n p).natDegree ≤ n := natDegree_reflect_le.trans (max_le le_rfl hd)
  have he := expand_contract_of_support (f := reflect n p) (by decide : 0 < 2) (by
    intro i hi
    have := (le_natDegree_of_ne_zero hi).trans ht
    rw [coeff_reflect,revAt_le this] at hi
    have hu := hs _ hi
    unfold Nat.ModEq at hu
    omega)
  refine ⟨_,?_,he⟩
  rw [he,natDegree_expand] at ht
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem descending {A B D : K[X]} (hf : f.Monic) (hd : f.natDegree = 14)
    (hg : g.natDegree = 21) (hL : L.natDegree ≤ 7)
    (ha : reflect 14 f = expand K 2 A) (hb : reflect 21 g = expand K 2 B)
    (hc : reflect 7 L = expand K 2 D) (hv : f ∣ C v*g-L^3) :
    A ∣ C v*B-D^3 := by
  obtain ⟨W,hW⟩ := hv
  have hw : W.natDegree ≤ 7 := by
    by_cases hz : W = 0
    · simp [hz]
    have hu := natDegree_sub_le (C v*g) (L^3)
    rw [hW,natDegree_mul hf.ne_zero hz,hd,natDegree_pow] at hu
    have := natDegree_C_mul_le v g
    omega
  have hh := congrArg (reflect 21) hW
  rw [reflect_sub,reflect_C_mul,hb,
    show L^3 = L^2*L from pow_succ _ _,show 21 = 14+7 by decide,
    reflect_mul _ _ (by rw [natDegree_pow]; omega : (L^2).natDegree ≤ 14) hL,
    pow_two,show 14 = 7+7 by decide,reflect_mul _ _ hL hL,hc,
    reflect_mul _ _ hd.le hw,ha] at hh
  have hi : expand K 2 (C v*B-D^3) = reflect 7 W*expand K 2 A := by
    rw [map_sub,map_mul,expand_C,map_pow,pow_succ,sq,hh,mul_comm]
  have hu := congrArg (contract 2) hi
  rw [contract_expand 2 (by decide),contract_mul_expand (by decide : 2 ≠ 0),mul_comm _ A] at hu
  exact ⟨_,hu⟩

theorem compatible_of_roots (hp : Plain f) (hf : f.Monic) (hc : u ≠ 0)
    (ht : theta 3 2 f g = C u*X) (hs : Interpolates f) :
    ∃ (L : K[X]) (v : K), L.natDegree ≤ 7 ∧ Supported 2 7 L ∧ v ≠ 0 ∧ f ∣ C v*g-L^3 := by
  obtain ⟨E,w,hE,hw,hv⟩ := hs
  let L := X*expand K 2 E
  refine ⟨L,3*w/u,?_,?_,div_ne_zero (mul_ne_zero (by norm_num) hw) hc,?_⟩
  · exact natDegree_mul_le.trans (by rw [natDegree_X,natDegree_expand]; omega)
  · intro i hi
    unfold L at hi
    cases i with
    | zero => simp at hi
    | succ i =>
      rw [coeff_X_mul,coeff_expand (by decide)] at hi
      split at hi
      · unfold Nat.ModEq; omega
      contradiction
  rw [theta_eq,mul_comm (C u)] at ht
  have he := mul_left_cancel₀ X_ne_zero ht
  by_cases hz : C (3*w/u)*g-L^3 = 0
  · rw [hz]; exact dvd_zero _
  apply dvd_of_orders hf.ne_zero
  intro z
  by_cases hn : 0 < f.rootMultiplicity z
  · rw [hp.simple hn]
    have hr := (rootMultiplicity_pos hf.ne_zero).mp hn
    have hu := hv z hr
    have h := congrArg (eval z) he
    norm_num [hr.eq_zero] at h
    apply (rootMultiplicity_pos hz).mpr
    rw [IsRoot,eval_sub,eval_mul,eval_C,eval_pow,show L = _ from rfl,eval_mul,eval_X,expand_eval]
    apply mul_left_cancel₀ (mul_ne_zero hc (show (derivative f).eval z ≠ 0 from
      fun h => hw (by rw [← hu,h,mul_zero])))
    rw [mul_zero]
    field_simp
    linear_combination w*h-u*hu
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem ref_pair (hm : f.Monic) (hd : f.natDegree = n) (hs : Supported 2 n f) :
    ∃ g, Reflected 2 n f 1 g := by
  apply reflected (by decide) hd.le one_ne_zero (hd ▸ hm.coeff_natDegree)
  intro i hi hh
  by_contra hn
  have := hs i hn
  unfold Nat.ModEq at this
  omega

theorem model (hm : f.Monic) (hf : f.natDegree = 14) (hp : Plain f)
    (hi : Interpolates f) (hs : Clock 5 2 f g u) :
    ∃ A B : K[X], Model A B := by
  obtain ⟨T,hT,hd,he⟩ := hs.simple_bracket (m := 3) (n := 2) (by omega) (fun z => by
    by_cases hz : 0 < f.rootMultiplicity z
    · exact (hp.simple hz).le
    omega)
  let U := unitLeading T
  let c := T.leadingCoeff⁻¹*u
  have hc : c ≠ 0 := mul_ne_zero (inv_ne_zero (leadingCoeff_ne_zero.mpr hT)) hs.source
  have hU : U.natDegree = 21 := by rw [unit_degree hT]; omega
  have ht : theta 3 2 f U = C c*X := by
    unfold U c
    rw [unitLeading,mul_comm T,theta_scale,he,map_mul,mul_assoc]
  have part : Part 3 2 21 f U :=
    ⟨by decide,by omega,unit_monic hT,hU,by rw [ht,natDegree_C_mul hc,natDegree_X,hf]; decide⟩
  obtain ⟨L,v,hL,h₁,hv,hdv⟩ := compatible_of_roots hp hm hc ht hi
  obtain ⟨E,hE,h₂⟩ := compress hL h₁ (m := 3) rfl
  obtain ⟨_,ho,_⟩ := hp
  obtain ⟨A,hA⟩ := ref_pair hm hf (hf ▸ ho.supported)
  obtain ⟨B,hB⟩ := ref_pair part.monic hU (part.character ho.supported)
  have hh := hA.bracket (m := 3) (n := 2) hB one_ne_zero one_ne_zero (by decide) hf.le hU.le
    (by decide) (s := 17) (by decide) (L := -c) (by
      rw [theta_eq,mul_comm (C c)] at ht
      have hw := mul_left_cancel₀ X_ne_zero ht
      rw [map_neg]
      linear_combination -hw)
  have hn : (-c/(1*1*↑(2:ℕ))) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) (by norm_num)
  have hb := theta_le 3 2 A B
  rw [hh,natDegree_C_mul hn,natDegree_X_pow] at hb
  have := hA.low
  have := hB.low
  refine ⟨A,B,hA.base,hB.base,by omega,by omega,⟨_,hn,hh⟩,E,v,hE,hv,?_⟩
  exact descending hm hf hU hL (by simpa using hA.eqn) (by simpa using hB.eqn) h₂ hdv

theorem Stage.model (s : Stage P Q a g) (h : Input P Q R f J a b) (ho : Plain g) :
    ∃ A B : K[X], Model A B := by
  obtain ⟨_,hc⟩ := s.clock
  exact SevenPairs.model s.monic s.degree ho (s.interpolate h ho) hc

end J2.SevenPairs
