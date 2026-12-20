module

public import J2.FourHundred.FiveDelay
public import J2.FourHundred.FivePair
public import J2.MomentOrder.Chart
public import J2.DoubleTests.Exclude

/-! # A linear weight separates the two fivefold charts at index sixty-seven -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.Five
open Polynomial Poles Residue Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {f : Polynomial K} {z J v : K} {j : ℕ}

theorem Pair.early (h : Pair z f J P Q) (hj : j ≤ 63)
    (hv : AtIndex P Q 30 512 j v) : v = 0 := by
  obtain ⟨a,ha,hb⟩ := h.border_form
  obtain ⟨u,w,hu,hw,rfl⟩ := AtIndex.split (k := 15) (l := 15) hv (by decide) (by decide)
    (by omega) ha (Ne.symm h.nz) hb
  have hm : Chart (center 0 P) (center 0 Q) 3 5 30 9 5 := by
    simpa only [center,map_zero,add_zero,subst_id] using h.main
  rw [delay (i := j) (G := 1) hm (.inl (by omega)) u (by simpa using hu),
    delay (i := j) (G := 1) h.side (.inl (by omega)) w (by simpa using hw),add_zero]

theorem Pair.probe (h : Pair z f J P Q) (hp : Level (dir 1 11) P 30)
    (hq : Level (dir 1 11) Q 50) :
    Value P ((y K-MvPolynomial.C z)*Q) 15 512 67 0 := by
  have ht : AtIndex P (vertical (X-C z)*Q) 30 512 67 0 := by
    refine MomentOrder.chart_top h.main hp hq h.degree (by decide) (by decide)
      (E' := 240) (F' := 400) rfl rfl (by decide) (natDegree_X_sub_C z)
      (monic_X_sub_C z) (by decide) ?_
    intro p hp j hj
    obtain rfl : p = 0 := by omega
    refine ⟨1,monic_one,natDegree_one,fun v hv => h.early (j := j) (by omega) ?_⟩
    simpa only [map_one,one_mul] using hv
  obtain ⟨a,ha,hb⟩ := h.border_form
  rw [map_sub,vertical_X,vertical_C] at ht
  obtain ⟨u,w,hu,hw,he⟩ := AtIndex.split (k := 15) (l := 15) ht (by decide)
    (by decide) (by decide) ha (Ne.symm h.nz) hb
  rw [delay h.side (.inr ⟨rfl,rfl⟩) _ hw,add_zero] at he
  rw [he]
  simpa only [center,map_zero,add_zero,subst_id] using hu

theorem Pair.read (h : Pair z f J P Q) (hp : Level (dir 1 11) P 30)
    (hq : Level (dir 1 11) Q 50) :
    Test (focus 5 1 15 P) (focus 5 1 25 Q) 15 128 12 0 := by
  let G := zoom 5 1 (y K-MvPolynomial.C z)
  have he : zoom 5 1 ((y K-MvPolynomial.C z)*Q) = x K^125*(G*focus 5 1 25 Q) := by
    have hb : Bound (inward 5 1) Q (-((125:ℕ):ℤ)) := h.right
    rw [map_mul,zoom_eq hb,mul_left_comm]
    rfl
  have hu := (h.probe hp hq).zoom_to (a := 5) (b := 1) (by decide) (by decide)
    (by decide) h.left he (j := 12) (M := 128) rfl (by decide)
  have hb : border G = C (-z) := by simp [G,zoom]
  refine ⟨MvPolynomial.C (-z)⁻¹*G,0,?_,fun _ => rfl,?_⟩
  · rw [map_mul,border_C,hb,← map_mul,inv_mul_cancel₀ (neg_ne_zero.mpr h.nz),map_one,
      map_zero,zero_mul,sub_zero,pow_zero]
  simpa only [map_one,one_mul,mul_assoc] using hu.scale_zero one_ne_zero (-z)⁻¹

theorem impossible (g : Routed P Q H z 3 5 70 10 20 5 5 1 5 4 2
    ⟨70,10,[(⟨70,10,10,1,10⟩,[5])]⟩) : False := by
  obtain ⟨_,_,_,_,h,hp,hq⟩ := input g
  have r := DoubleTests.roots g.toBranch (by decide) (by decide +kernel)
  apply r.exclude h.inner rfl (by decide) (by decide) (by decide) (l := 1)
    (by decide) (by decide +kernel) (a := 12) (b := 5) (by decide) (.inl rfl)
    rfl rfl (i := 12) rfl (N := 128) (by decide) (by decide) (by decide)
  intro j hj
  rw [show j = 0 by omega]
  exact h.read hp hq

end J2.FourHundred.Five
