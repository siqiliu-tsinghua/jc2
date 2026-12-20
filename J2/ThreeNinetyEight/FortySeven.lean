module

public import J2.ThreeNinetyEight.Table
public import J2.TwoFiftyTwo.Twenty.Moment
public import J2.Path.SingleOrbit
public import J2.MomentOrder.Chart
public import J2.Residue.ChildDelay
import J2.Residue.ReadZoom
import J2.TwoForty.Triple.Away

/-! # The sevenfold pair over the twentyfold point of a degree 36 column -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight
open Polynomial Residue Poles Cluster Opposite GD TwoFiftyTwo.Twenty

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

omit [CharZero K] [IsAlgClosed K] in
private theorem coefficients {F : K[X]} (hz : F.eval 0 = z^4) (hm : f.Monic) (hd : f.natDegree = 20) {r : ℕ} (hp : Bound (inward 1 2) P (-↑(r*20:ℕ)))
    (hs : border P = (X^20*F)^r)
    (hu : ∃ c : K, c ≠ 0 ∧ border (focus 1 2 (r*20) P) =
      C c*f^r) :
    border (focus 1 2 (r*20) P) = (C (z^4)*f)^r := by
  obtain ⟨c,_,he⟩ := hu
  have hm' := hm.pow r
  have hd' : (f^r).natDegree = r*20 := by rw [natDegree_pow,hd]
  have hp' : Bound (inward (↑(1:ℕ)) (↑(2:ℕ))) P (-((↑(1:ℕ):ℤ)*↑(r*20:ℕ))) := by simpa
  have ht := hp'.initial_top (by decide)
  change (border (focus 1 2 (r*20) P)).coeff (r*20) = _ at ht
  have hx := coeff_X_pow_mul ((F)^r) (r*20) 0
  rw [zero_add] at hx
  rw [he,coeff_C_mul,← hd',hm'.coeff_natDegree,hd',mul_one,hs,mul_pow,← pow_mul,
    mul_comm 20,hx,coeff_zero_eq_eval_zero,eval_pow,hz] at ht
  rw [he,ht]
  simp only [mul_pow,map_pow]

private theorem stage (g : Data 2 3 12 2 36 4 P Q R f J) (h₀ : f.rootMultiplicity 0 = 20) :
    ∃ z b f, z ≠ 0 ∧ Stage P Q z b f := by
  obtain ⟨F,hF,hn⟩ := f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd g.monic.ne_zero 0
  rw [map_zero,sub_zero,h₀] at hF
  rw [dvd_iff_isRoot,IsRoot] at hn
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (F.eval 0) (by decide : 0 < 4)
  have hz' : z ≠ 0 := by rintro rfl; simp [← hz] at hn
  have h : Chart P Q 2 3 12 2 20 := g.at_zero h₀ (by decide)
  obtain ⟨H,L,t,u,s,ho,hl⟩ := resolve h
  have hn := s.col_ne t.bp
  obtain ⟨hm,hd,hp,hq⟩ := s.normalized t
  obtain ⟨b,hb,h₁⟩ := Cluster.realize hn ho (show 7 ∈ masses L by simp [hl])
  have h₂ : (col H).rootMultiplicity (-b) = 7 := by
    rw [← unit_order hn,ho.order (neg_ne_zero.mpr hb),neg_sq,← ho.order hb,unit_order hn,h₁]
  obtain ⟨S,hc,_⟩ := h.clock t u s
  refine ⟨z,b,unitLeading (col H),hz',hb,t,hm,hd,⟨L,ho,hl⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (unit_order hn b).trans h₁
  · exact (unit_order hn (-b)).trans h₂
  · have hh := Chart.focus_source h t u
    norm_num only [Nat.cast_ofNat, Nat.reduceMul] at hh
    exact hh
  · exact ⟨S,-(↑(2:ℕ):K)/↑(2:ℕ),unit_clock hc⟩
  · exact coefficients hz.symm (r := 2) (P := P) (z := z) hm hd (by simpa using t.first) (by rw [g.first,hF]) hp
  · exact coefficients hz.symm (r := 3) (P := Q) (z := z) hm hd (by simpa using t.second) (by rw [g.second,hF]) hq
  intro a ha
  exact h.child (l := 7) t u s a (by rcases ha with rfl|rfl <;> assumption) (by decide)

private theorem twentyEarly (h : Chart P Q 2 3 12 2 20)
    (hi : i ≤ 12) (hw : Value P Q 40 128 i v) : v = 0 := by
  obtain ⟨H,L,t,u,s,ho,hl⟩ := TwoFiftyTwo.Twenty.resolve h
  by_cases he : 2*i+39 < 60
  · exact hw.early (by decide) t.ap t.bp t.first t.second he (by decide)
  have hx : zoom 1 2 Q = x K^60*right Q := zoom_eq (m := 60) t.second
  have hv := hw.zoom_to (by decide) t.ap t.bp t.first hx
    (j := 2*i+39-60) (M := 32) (by omega) (by decide)
  refine h.after_split t u s (i := 2*i+39-60) (G := 1) (by rwa [one_mul]) (by omega) ?_
  intro a m hm ha
  subst m
  have hn := s.col_ne t.bp
  have hz := ho.order_zero
  rw [unit_order hn] at hz
  have hd := TwoForty.First.member hn (by rwa [hz]) a hm (L := L) (b := 2)
  rw [hz,hl] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hd
  rcases hd with hd|hd|hd
  · omega
  · rw [hd]
    exact .inr ⟨by decide,1,2,by decide +kernel,by decide,rfl,by omega,by decide⟩
  rw [hd]
  exact .inl ⟨by decide,by omega⟩

open scoped Classical

private theorem isolateTwenty (h : Face 2 3 12 2 36 P Q f J) (hz : f.rootMultiplicity z = 20)
    (hl : ∀ t, t ≠ z → f.rootMultiplicity t ≤ 6)
    (hi : i ≤ 13) (hv : AtIndex P (G*Q) 72 128 i v) :
    Value (center z P) (center z (G*Q)) 40 128 i v := by
  obtain ⟨w,he,hw⟩ := hv.root_sum (c := 1) (r := 2) (m := 36)
    (by rw [map_one,one_mul,h.first]) one_ne_zero h.monic h.degree
    (by decide) (by decide) (by omega)
  rw [Finset.sum_eq_single_of_mem z ((GD.root_mem h.monic.ne_zero).mpr
    (by rw [hz]; decide))] at he
  · have hx := hw z ((rootMultiplicity_pos h.monic.ne_zero).mp (by rw [hz]; decide))
    rw [hz,he] at hx
    exact hx
  intro a ha hn
  have hp := (GD.root_mem h.monic.ne_zero).mp ha
  have hm := hl a hn
  obtain ⟨_,_,ht,hb,hr⟩ := hw a ((rootMultiplicity_pos h.monic.ne_zero).mp hp)
  by_contra hc
  have ht' := ht.power_weight (by omega) hb (by omega : i+2*(2*12) < 128)
    (hr.trans_ne hc) ((h.source.multiple G).centered a) (by omega)
  have h₁ : (↑(2*12:ℕ):ℤ)+i-↑(3*12:ℕ) ≤ 1 := by omega
  have := mul_le_mul_of_nonneg_right h₁ (Int.natCast_nonneg (2*f.rootMultiplicity a))
  omega

private theorem contradictionTwenty (h : Data 2 3 12 2 36 4 P Q R f J) (hz : f.rootMultiplicity z = 20)
    (hl : ∀ t, t ≠ z → f.rootMultiplicity t ≤ 6) : False := by
  have ht := h.translate z
  obtain ⟨a,b,L,ha,t⟩ := stage ht (by
    rw [rootMultiplicity_eq_natTrailingDegree,map_zero,add_zero,comp_X,
      ← rootMultiplicity_eq_natTrailingDegree,hz])
  have hp : Level (dir 1 4) P 72 := h.table.first
  have hq : Level (dir 1 4) Q 108 := h.table.second
  have hd : (border P).natDegree = 72 := by rw [h.first,natDegree_pow,h.degree]
  have hv : AtIndex P (vertical (X-C z)*Q^1) 72 128 13 0 := by
    refine MomentOrder.power_top h.source (by decide) hp hq hd (by decide) (by decide)
      (E' := 264) (F' := 396) rfl rfl (by decide) (natDegree_X_sub_C z)
      (monic_X_sub_C z) (by decide) ?_
    intro p hp j hj
    obtain rfl : p = 0 := by omega
    refine ⟨1,monic_one,natDegree_one,fun v hv => ?_⟩
    rw [pow_one] at hv
    have hw := isolateTwenty h.toFace hz hl (by omega) hv
    rw [map_one,one_mul] at hw
    exact twentyEarly (h.chart hz (by decide)) (by omega) hw
  rw [pow_one,map_sub,vertical_X,vertical_C] at hv
  have hw := isolateTwenty h.toFace hz hl le_rfl hv
  rw [map_mul,map_sub,show center z (y K) = MvPolynomial.C z+y K by simp [center,add_comm],
    show center z (MvPolynomial.C z) = MvPolynomial.C z by simp [center],add_sub_cancel_left] at hw
  have he : AtIndex P (1*Q) 72 128 13 (entry R 13 71) := by
    rw [one_mul]
    exact ⟨P,R,h.table.forward _,rfl⟩
  have hh := isolateTwenty h.toFace hz hl le_rfl he
  rw [one_mul] at hh
  exact t.distinguish ha (t.even hh) (t.weighted hw) rfl

theorem track47 (g : Routed P Q H z 2 3 96 36 96 36 3 1 12 2 20 ⟨96,6,[]⟩) : False := by
  obtain ⟨U,V,W,F,J,h,hw,_,he⟩ := input_column g.toBranch (γ := 4) rfl rfl
  have hl := (g.toBranch.single_orbit (l := 6) (by decide) (by decide +kernel)).2
  exact contradictionTwenty h hw (by rw [he]; exact hl)

end J2.ThreeNinetyEight
