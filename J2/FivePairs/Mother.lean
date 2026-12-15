module

public import J2.FivePairs.Interpolation
public import J2.GD.Jet.FreeOrbit
public import J2.GD.Jet.Theta
public import J2.GD.Reflection

/-! # Squarefree orbit reduction to a bracket of degrees five and twelve -/

@[expose] public section
noncomputable section
namespace J2.FivePairs
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {k D c m n i j l N : ℕ}

open Approx

open SevenPairs Opposite

open GD
variable {E S : K[X]} {r : K}

structure Bracket (f g : K[X]) : Prop where
  f0 : f.coeff 0 = 1
  g0 : g.coeff 0 = 1
  df : f.natDegree = 5
  dg : g.natDegree = 12
  source : ∃ c : K, c ≠ 0 ∧ theta 3 2 f g = C c*X^17

omit [CharZero K] in
theorem Split.degree (ho : Split g L) : L.natDegree = 5 := by
  rw [← masses_total,ho.simple]; rfl

omit [CharZero K] [IsAlgClosed K] in
theorem Split.ones (ho : Split g L) (hz : 0 < L.rootMultiplicity z) : L.rootMultiplicity z = 1 := by
  have hh := (masses_mem L).mpr ⟨_,(GD.root_mem ho.ne).mpr hz,rfl⟩
  simpa [ho.simple] using hh

theorem mother (s : Stage P Q a g) (ho : Split g L) :
    ∃ S : K[X], Bracket L.reverse S := by
  obtain ⟨A,hA⟩ := s.clock
  have hm : L.Monic := by
    have hf := s.monic
    rw [Monic,ho.split,leadingCoeff_mul,(monic_X_pow _).leadingCoeff,one_mul,
      leadingCoeff_expand ho.pp] at hf
    exact hf
  have hd := ho.degree
  have hs : L.Separable := by
    classical
    apply (nodup_roots_iff_of_splits ho.ne (IsAlgClosed.splits _)).mp
    apply Multiset.nodup_iff_count_le_one.mpr
    intro z
    rw [count_roots]
    by_contra! hh
    exact (ho.ones (z := z) (by omega)).not_gt hh
  obtain ⟨T,hT,hD⟩ := ho.squarefree_jet hA (by decide) (by omega) hm hs (k := 17) (by decide)
    (by rw [ho.total,hd]) (by decide)
  have ht : T ≠ 0 := by intro h; have := hT.value; simp [h] at this
  have hn : L.reverse.coeff 5 ≠ 0 := by
    rw [coeff_reverse,hd,revAt_le (by decide)]
    exact (coeff_zero_eq_eval_zero L).trans_ne ho.nz
  have hf := le_antisymm ((reverse_natDegree_le L).trans_eq hd) (le_natDegree_of_ne_zero hn)
  have hf' := ne_zero_of_natDegree_gt (hf.trans_gt (by decide : 0 < 5))
  obtain ⟨hh,hq⟩ := theta_degree (m := 3) (n := 2) hf' ht (by omega)
  have hu : X^17 ∣ theta 3 2 L.reverse T := hT.theta_eq
  have hb := natDegree_le_of_dvd hu hh
  rw [natDegree_X_pow] at hb
  have hc : (theta 3 2 L.reverse T).natDegree = 17 := by omega
  refine ⟨T,?_,?_,hf,by omega,_,?_,polynomial_single (n := 17) ?_⟩
  · rw [coeff_zero_eq_eval_zero,hT.base]
  · rw [coeff_zero_eq_eval_zero,hT.value]
  · rw [← hc,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hh
  intro i hi
  rcases lt_or_gt_of_ne hi with hi|hi
  · exact (X_pow_dvd_iff.mp hu) i hi
  exact coeff_eq_zero_of_natDegree_lt (hc.trans_lt hi)

omit [CharZero K] [IsAlgClosed K] in
theorem reverse_theta (df : f.natDegree ≤ 5) (dg : g.natDegree ≤ 12)
    (he : theta 3 2 f g = C u*X^17) :
    let A := Polynomial.reflect 5 f
    let B := Polynomial.reflect 12 g
    (-9:K[X])*(A*B)-3*(GD.radial A*B)+2*(A*GD.radial B) = C u := by
  have hh := congrArg (Polynomial.reflect (5+12)) he
  rw [theta,reflect_sub,← map_natCast C,← map_natCast C,reflect_C_mul,reflect_C_mul,
    reflect_mul _ _ ((radial_le _).trans df) dg,
    reflect_mul _ _ df ((radial_le _).trans dg),
    reflect_radial df,reflect_radial dg,map_natCast,map_natCast,
    reflect_C_mul,reflect_monomial,revAt_le le_rfl,
    Nat.sub_self,pow_zero,mul_one] at hh
  push_cast at hh
  linear_combination hh

omit [CharZero K] [IsAlgClosed K] in
theorem reverse_dvd (hd : f.natDegree = 5) (hN : g.natDegree ≤ 12) (hl : E.natDegree ≤ 4)
    (hu : f ∣ C v*g-E^3) :
    reflect 5 f ∣ C v*reflect 12 g-(reflect 4 E)^3 := by
  obtain ⟨D,hD⟩ := hu
  have ht : D.natDegree ≤ 7 := by
    by_cases h₀ : D = 0
    · simp [h₀]
    have hh := natDegree_sub_le (C v*g) (E^3)
    rw [hD,natDegree_mul (ne_zero_of_natDegree_gt (hd.trans_gt (by decide : 0 < 5))) h₀,hd,natDegree_pow] at hh
    have := (natDegree_C_mul_le v g).trans hN
    omega
  refine ⟨reflect 7 D,?_⟩
  have hh := congrArg (Polynomial.reflect 12) hD
  rw [reflect_sub,reflect_C_mul,
      show E^3 = E^2*E from pow_succ _ _,show 12 = 8+4 by decide,
      reflect_mul _ _ (by rw [natDegree_pow]; omega : (E^2).natDegree ≤ 8) hl,
      sq,show 8 = 4+4 by decide,reflect_mul _ _ hl hl,show 4+4+4 = 5+7 by decide,
      reflect_mul _ _ hd.le ht] at hh
  rw [pow_succ,sq,hh]

omit [CharZero K] [IsAlgClosed K] in
theorem Bracket.reflect (h : Bracket L.reverse S) (hd : L.natDegree = 5) :
    let N := Polynomial.reflect 12 S
    (-9:K[X])*(L*N)-3*(GD.radial L*N)+2*(L*GD.radial N) = C (-9*L.eval 0*S.coeff 12) := by
  obtain ⟨c,_,he⟩ := h.source
  have h₀ := theta_top 3 2 L.reverse S
  rw [h.df,h.dg,he,coeff_C_mul_X_pow,ite_eq_left (by decide),
    ← coeff_natDegree,← coeff_natDegree,h.df,h.dg,coeff_reverse,hd,revAt_le (by decide),
    Nat.sub_self,coeff_zero_eq_eval_zero] at h₀
  have hh := reverse_theta h.df.le h.dg.le he
  simp only [reverse,hd,reflect_reflect] at hh
  push_cast at h₀
  rw [show c = -9*L.eval 0*S.coeff 12 by linear_combination h₀] at hh
  linear_combination hh

def Compatible (f g : K[X]) (r : K) : Prop :=
  ∃ (E : K[X]) (v : K), E.natDegree ≤ 4 ∧ v ≠ 0 ∧ f ∣ C v*g-E^3 ∧
    E.coeff 4^3+3*v*g.coeff 12*r = 0

theorem Relation.compatible (h : Relation L E v r) (ho : Split g L)
    (hb : Bracket L.reverse S) : Compatible L.reverse S r := by
  let N := reflect 12 S
  have hd := ho.degree
  have hn : S.coeff 12 ≠ 0 := by
    rw [← hb.dg,coeff_natDegree,leadingCoeff_ne_zero]
    exact ne_zero_of_natDegree_gt (hb.dg.trans_gt (by decide : 0 < 12))
  let c := 3*L.eval 0*S.coeff 12
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ho.nz) hn
  have hu : L ∣ C (v/c)*N-E^3 := by
    by_cases hz : C (v/c)*N-E^3 = 0
    · rw [hz]; exact dvd_zero _
    apply GD.dvd_of_orders ho.ne
    intro z
    by_cases hm : 0 < L.rootMultiplicity z
    · rw [ho.ones hm]
      have ht := (rootMultiplicity_pos ho.ne).mp hm
      have hh := h.points z ht
      have hp := congrArg (eval z) (hb.reflect hd)
      norm_num [GD.radial,ht.eq_zero] at hp
      have hN : z*(derivative L).eval z * N.eval z = c := by
        unfold c N
        linear_combination hp/3
      apply (rootMultiplicity_pos hz).mpr
      rw [IsRoot,eval_sub,eval_mul,eval_C,eval_pow]
      apply mul_left_cancel₀ hc
      rw [mul_zero,mul_sub,← mul_assoc,mul_div_cancel₀ _ hc,← hN,← hh]
      ring
    omega
  have hN : N.natDegree ≤ 12 := natDegree_reflect_le.trans (max_le le_rfl hb.dg.le)
  refine ⟨reflect 4 E,v/c,natDegree_reflect_le.trans (max_le le_rfl h.low),div_ne_zero h.nz hc,?_,?_⟩
  · have hh := reverse_dvd hd hN h.low hu
    rw [show N = _ from rfl,reflect_reflect] at hh
    rw [reverse,hd]
    exact hh
  rw [coeff_reflect,revAt_le le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero]
  unfold c
  have h₀ := ho.nz
  field_simp
  linear_combination h.centre

structure Model (f g : K[X]) (r : K) : Prop extends Bracket f g where
  cube : Compatible f g r
  angle : Quartic r

theorem model (s : Stage P Q a g) (h : Input P Q R f J a b) (ho : Split g L) :
    ∃ A B : K[X], ∃ r, Model A B r := by
  obtain ⟨E,v,r,hr⟩ := related s h ho
  obtain ⟨S,hs⟩ := mother s ho
  exact ⟨_,_,r,hs,hr.compatible ho hs,hr.angle⟩

end J2.FivePairs
