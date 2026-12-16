module

public import J2.SevenGap.Ten
public import J2.MomentOrder.Single
public import J2.Cover.Full
public import J2.Poles.Translate
public import J2.Path.SingleOrbit
public import J2.Path.Witness

/-! # Two quintuple descendants among four light double points -/

@[expose] public section
noncomputable section
namespace J2.ThreeThirtyFive
open Polynomial Residue Poles Cluster GD

open TwoTen.Ten

variable {K : Type*} [Field K] {P Q R H : Plane K} {z b J : K} {f : K[X]}

private theorem head_pair {g : K[X]} (hg : g.eval 0 = z^2) {r : ℕ} (hp : Bound (inward 1 2) P (-↑(r*10:ℕ)))
    (hs : border P = (X^10*g)^r)
    (hu : ∃ c : K, c ≠ 0 ∧ border (focus 1 2 (r*10) P) =
      C c*(((X-C b)*(X+C b))^5)^r) :
    border (focus 1 2 (r*10) P) = (pair z b)^r := by
  obtain ⟨c,_,he⟩ := hu
  have hm := (((monic_X_sub_C b).mul (monic_X_add_C b)).pow 5).pow r
  have hd : ((((X-C b)*(X+C b))^5)^r).natDegree = r*10 := by
    rw [natDegree_pow,natDegree_pow,natDegree_mul (monic_X_sub_C b).ne_zero
      (monic_X_add_C b).ne_zero,natDegree_X_sub_C,natDegree_X_add_C]
  have hp' : Bound (inward (↑(1:ℕ)) (↑(2:ℕ))) P (-((↑(1:ℕ):ℤ)*↑(r*10:ℕ))) := by simpa
  have ht := hp'.initial_top (by decide)
  change (border (focus 1 2 (r*10) P)).coeff (r*10) = _ at ht
  have hx := coeff_X_pow_mul ((g)^r) (r*10) 0
  rw [zero_add] at hx
  rw [he,coeff_C_mul,← hd,hm.coeff_natDegree,hd,mul_one,hs,mul_pow,← pow_mul,
    mul_comm 10,hx,coeff_zero_eq_eval_zero,eval_pow,hg] at ht
  rw [he,TwoTen.Ten.pair,ht]
  simp only [mul_pow,map_pow]

variable [CharZero K] [IsAlgClosed K]

private theorem two_fives (g : Face 3 5 6 2 18 P Q f J) (hz : f.rootMultiplicity 0 = 10) :
    ∃ a b, a ≠ 0 ∧ Stage P Q a b := by
  obtain ⟨L,hf₀,hh'⟩ := order_factor g.monic.ne_zero 0
  rw [hz,map_zero,sub_zero] at hf₀
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (L.eval 0) (by decide : 0 < 2)
  have hn' : a ≠ 0 := fun hx => hh' (by rw [← ha,hx];norm_num)
  have h := g.at_zero hz (by decide)
  obtain ⟨H,b,t,u,s,hb,h₁,h₂⟩ := TwoTen.Ten.resolve h
  have hn := s.col_ne t.bp
  obtain ⟨α,β,hα,hβ,hp,hq⟩ := s.powers
  have hf := TwoTen.Ten.factor (unit_monic hn) ((unit_degree hn).trans (s.degree t.bp)) hb
    ((unit_order hn _).trans h₁) ((unit_order hn _).trans h₂)
  have hh (a : K) (ha : a = b ∨ a = -b) :
      Chart (center a (left P)) (center a (right Q)) 3 5 2 3 5 :=
    h.child t u s a (by rcases ha with rfl|rfl <;> assumption) (by decide)
  refine ⟨a,b,hn',hb,t,head_pair (z := a) ha.symm (by simpa using t.first) (g.first.trans (congrArg (·^3) hf₀)) ?_,
    head_pair (z := a) ha.symm (by simpa using t.second) (g.second.trans (congrArg (·^5) hf₀)) ?_,hh,?_⟩
  · rw [← hf]
    apply TwoHundred.scalar_lead hn hα
    rw [focus,t.first.border_reindex]
    change col (front P (3*10) 1 2) = _
    rw [hp,map_mul,col_C,map_pow]
  · rw [← hf]
    apply TwoHundred.scalar_lead hn hβ
    rw [focus,t.second.border_reindex]
    change col (front Q (5*10) 1 2) = _
    rw [hq,map_mul,col_C,map_pow]
  · intro a ha
    obtain ⟨U,V,path,_,t'⟩ := (hh a ha).forced (a := 1) (b := 3) (by decide +kernel)
      (by decide) rfl
    obtain ⟨rfl,rfl⟩ := Sixfold.same path t' (by decide)
    exact t'

private theorem exclude_ten (h : Data 3 5 6 2 18 4 P Q R f J) (hz : f.rootMultiplicity 0 = 10)
    (hl : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 3) : False := by
  obtain ⟨a,b,ha,s⟩ := two_fives h.toFace hz
  have hd : (border Q).natDegree = 90 := by rw [h.second,natDegree_pow,h.degree]
  have select {i : ℕ} {v : K} {G : Plane K} (hi : i ≤ 7)
      (hv : AtIndex Q (G*P^2) 90 100 i v) : Value Q (G*P^2) 50 100 i v := by
    have hj : PowerSource Q (G*P^2) 30 36 2 := ⟨P,18,2,dvd_mul_left _ _,rfl,h.source.swap⟩
    exact MomentOrder.at_heavy (i := i) (r := 5) (m := 18) (l := 3) (N := 100) hv hj one_ne_zero (by simpa using h.second) h.monic h.degree
      (by decide) (by decide) hz (by decide) hl (by decide) (by omega) (by omega)
  have low (i : ℕ) (hi : i ≤ 6) (v : K) (hv : AtIndex Q (P^2) 90 100 i v) : v = 0 := by
    have hh := select (G := 1) (by omega : i ≤ 7) (v := v) (by simpa)
    exact SevenGap.pair_early s ha hi (by simpa using hh)
  have test (g : K[X]) (hm : g.Monic) (hg : g.natDegree ≤ 1) :
      Value Q (vertical g*P^2) 50 100 7 0 := by
    apply select (by decide)
    refine MomentOrder.power_top h.source.swap (by decide) h.table.second h.table.first hd
      (by decide) (by decide) (E' := 330) rfl (F' := 198) rfl (by decide) rfl hm (by omega) ?_
    intro q hq i hi
    obtain rfl : q = 0 := by omega
    refine ⟨1,monic_one,natDegree_one,fun v hv => low i (by omega) v ?_⟩
    simpa using hv
  exact s.distinguish ha (s.even (by simpa using test 1 monic_one (by simp)))
    (s.weighted (w := 0) (by simpa using test X monic_X (by simp))) rfl

theorem ten (g : Routed P Q H z 3 5 48 18 48 18 3 1 6 2 10 ⟨48,3,[]⟩) : False := by
  have h := g.toBranch
  obtain ⟨_,_,_,_,t,_,_⟩ := Cover.full h (γ := 4) rfl rfl
  obtain ⟨hz,hl⟩ := h.single_orbit (l := 3) (by decide) (by decide +kernel)
  apply exclude_ten (t.translate (z^3))
  · rw [order_comp t.monic.ne_zero (by rw [derivative_add,derivative_C];simp),eval_add,eval_X,eval_C,zero_add,hz]
  intro w hw
  rw [order_comp t.monic.ne_zero (by rw [derivative_add,derivative_C];simp),eval_add,eval_X,eval_C]
  exact hl _ (by simpa using hw)

end J2.ThreeThirtyFive
