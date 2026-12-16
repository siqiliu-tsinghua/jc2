module

public import J2.Residue.FirstMoment
public import J2.TwoForty.Sixth
public import J2.TwentyOne.End
public import J2.Residue.Linear
public import J2.Poles.Angle

/-! # The first moment at a twenty-onefold point with a longer horizontal side -/

@[expose] public section
noncomputable section
namespace J2.ThreeTwentyNine
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b l : K}
    {f g L : K[X]} {D c m n i j k N : ℕ}


namespace Large

theorem early (h : Chart P Q 2 3 18 2 21) (hh : Value P Q 42 256 i w) (hi : i ≤ 19) :
    w = 0 := by
  classical
  obtain ⟨H,L,t,c,s,ho,hl⟩ := TwentyOne.opening h
  by_cases he : 3*i+2*41 < 2*63
  · exact hh.early (by decide) t.ap t.bp t.first t.second he (by decide)
  let j := 3*i+2*41-2*63
  have hj : j ≤ 13 := by unfold j; omega
  have hv : AtIndex (focus 2 3 42 P) (focus 2 3 63 Q) 42 160 j w :=
    hh.next (by decide) t.ap t.bp t.first t.second (by unfold j; omega) (by decide)
  obtain ⟨B,R,hr,rfl⟩ := hv
  by_contra hne
  obtain ⟨z,k,U,V,hk,_,hz,hw,hu,hn⟩ := hr.pole (by decide) (by omega : j < 160) hne
  obtain ⟨hm,hd,⟨α,ha,hp⟩,_⟩ := s.normalized t
  rw [hp,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero 2 hm.ne_zero)),
    rootMultiplicity_C,zero_add,order_pow hm.ne_zero] at hz
  by_cases h5 : (GD.unitLeading (col H)).rootMultiplicity z = 5
  · have hc := TwentyOne.chart_child h t c s z h5
    obtain ⟨U',V',path,_,t'⟩ := hc.forced (by decide +kernel) (by decide : Nat.Coprime 7 3) rfl
    obtain rfl : k = 10 := by omega
    have hval : Value _ _ 10 160 j _ := ⟨_,_,hw,hu,rfl⟩
    exact hn ((hval.shifts (by decide) path).early (by decide) t'.ap t'.bp
      t'.first t'.second (by omega) (by decide))
  have hz' : z ≠ 0 := by rintro rfl; rw [ho.order_zero] at hz; omega
  rw [ho.order hz'] at hz h5
  have hl' := (Opposite.masses_mem L).mpr ⟨z^3,(GD.root_mem ho.ne).mpr (by omega),rfl⟩
  simp [hl] at hl'
  obtain rfl : k = 4 := by omega
  have := hw.weight hk hu (by omega : j+2*24 < 160) hn
    ((TwentyOne.next_source h t c).centered z) (by decide)
  omega

open MvPolynomial in
theorem reduce (h : Chart P Q 2 3 18 2 21)
    (h₀ : Value P ((y K-MvPolynomial.C a*x K^3-MvPolynomial.C b*x K)*Q) 42 256 20 0)
    (h₁ : Value P Q 42 256 17 u) (h₂ : Value P Q 42 256 19 v) : False := by
  rw [early h h₁ (by decide)] at h₁
  rw [early h h₂ (by decide)] at h₂
  apply TwentyOne.nonzero h
  have hv := (h₀.add (h₁.pad a 3)).add (h₂.pad b 1)
  rw [show (y K-MvPolynomial.C a*x K^3-MvPolynomial.C b*x K)*Q+
    MvPolynomial.C a*(x K^3*Q)+MvPolynomial.C b*(x K^1*Q) = y K*Q by ring] at hv
  simpa only [mul_zero,add_zero] using hv

end Large

open MvPolynomial in
omit [CharZero K] [IsAlgClosed K] in
theorem Large.transform (z c d : K) :
    center z (reindex (mixed 3 1) 0 1
      (x K^3*y K-x K^3*MvPolynomial.C c-MvPolynomial.C d*x K-MvPolynomial.C z)) =
      y K-MvPolynomial.C c*x K^3-MvPolynomial.C d*x K := by
    rw [show x K^3*y K = monomial (idx 3 1) 1 by simp [monomial_pair],
      show x K^3*MvPolynomial.C c = monomial (idx 3 0) c by simp [monomial_pair,mul_comm],
      show MvPolynomial.C d*x K = monomial (idx 1 0) d by simp [monomial_pair]]
    simp only [map_sub,reindex_term,reindex_C]
    norm_num [wt_idx,center,monomial_pair]
    ring

theorem nineteenth (g : Routed P Q H z 2 3 81 27 63 27 3 1 18 2 21 ⟨63,9,[]⟩) : False := by
  obtain ⟨T,δ,hh,hs,hw⟩ := fifth_left_input (b := 27) g (by decide)
    (by decide +kernel) (by decide +kernel)
  obtain ⟨U,V,B,W,J,d,hf,hp,hb,hv,_⟩ := fifth_left_series g.toBranch hh hs hw (z^3)
    (by decide : 0 < 1) (fun d => (TwoForty.Five.weight _ δ d).1) (F := 54) rfl (e := 21) rfl
    (by decide : 20 < 256) (by decide)
  rw [pow_one] at hp
  obtain ⟨hz,_⟩ := g.toBranch.single_orbit (l := 9) (by decide) (by decide +kernel)
  have ho (t : K) : (border U).rootMultiplicity t =
      2*(GD.unitLeading (col H)).rootMultiplicity t := by
    rw [hf.first,order_pow hf.monic.ne_zero]
  have hsel {R S A : Plane K} {i : ℕ} (hr : Piece U A R S 54 256)
      (he : border R = border U) (hj : PowerSource U A 36 54 2) (hi : i ≤ 20) :
      Value (center (z^3) U) (center (z^3) A) 42 256 i (entry S i 53) := by
    refine hr.select_power (by rw [he,ho,hz]) (by decide) (by decide) (by omega) hj ?_
    intro t hn _
    have := Cover.two_orders hf.monic.ne_zero hn
    rw [hz,hf.degree] at this
    rw [he,ho]
    constructor
    · omega
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (show (36:ℤ)+i-54 ≤ 2 by omega) (by omega))
    omega
  have h₀ := hsel hp hb (hf.source.multiple _) (by decide : 20 ≤ 20)
  rw [hv,map_mul,cubicWeight,mul_sub,Nat.cast_ofNat,Nat.cast_one,Large.transform] at h₀
  obtain ⟨R,S,hr,he⟩ := prepared (P := U) (by rw [hf.first]; exact hf.monic.pow _)
    (by rw [hf.first,natDegree_pow,hf.degree] : (border U).natDegree = 54)
    (by decide) (by decide : 0 < 256) V
  exact Large.reduce (hf.chart hz (by decide)) h₀
    (hsel hr he hf.source.single (by decide : 17 ≤ 20))
    (hsel hr he hf.source.single (by decide : 19 ≤ 20))

end J2.ThreeTwentyNine
