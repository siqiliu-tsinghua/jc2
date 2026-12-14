module

public import J2.Section.Chart
public import J2.Section.Fit
public import J2.Section.Bracket

/-! # Two finite centres and one common section at infinity -/

@[expose] public section
noncomputable section
namespace J2.Section
open Polynomial TwoRoots

variable {K : Type*} [Field K] {P Q : Plane K} {A B D H R : Polynomial K}
    {f g : RatPlane K} {a b t : K}
    {z w : K} {p d e n m : ℕ}

theorem two_points [IsAlgClosed K] [CharZero K] (hk : Keller P Q) (ht : t ≠ 0)
    (ho : Over (X*(X-C t)) f) (h : Bounded (graph f P))
    (u : Values 0 f P Q) (v : Values t f P Q) : False := by
  let L := X*(X-C t)
  have hl : L ≠ 0 := mul_ne_zero X_ne_zero (X_sub_C_ne_zero _)
  have hd : L.natDegree = 2 := by
    rw [natDegree_mul X_ne_zero (X_sub_C_ne_zero _),natDegree_X,natDegree_X_sub_C]
  have roots (a : K) (ha : L.IsRoot a) : a = 0 ∨ a = t := by
    simpa [L,IsRoot,sub_eq_zero] using ha
  obtain ⟨U,hU⟩ := (ho.apply P).polynomial hl (fun a ha => by
    rcases roots a ha with rfl|rfl
    · exact u.1
    exact v.1)
  obtain ⟨c,rfl⟩ := h.constant hU
  have hr (a : K) (ha : L.IsRoot a) :
      ∃ b, LocalValue a (poly K L*graph f Q) b ∧ b ≠ 0 ∧ (derivative L).eval a ≠ 0 := by
    rcases roots a ha with rfl|rfl
    · obtain ⟨b,hb,hw⟩ := u.2
      rw [map_zero,sub_zero] at hw
      have h₁ := (LocalValue.of_poly 0 (X-C t)).mul hw
      rw [eval_sub,eval_X,eval_C,zero_sub,← mul_assoc,← map_mul,mul_comm (X-C t)] at h₁
      exact ⟨_,h₁,mul_ne_zero (neg_ne_zero.mpr ht) hb,by simp [L,ht]⟩
    obtain ⟨b,hb,hw⟩ := v.2
    have h₁ := (LocalValue.of_poly _ X).mul hw
    rw [eval_X,← mul_assoc,← map_mul] at h₁
    exact ⟨_,h₁,mul_ne_zero ht hb,by simp [L,ht]⟩
  have hv := (Over.of_poly L L).mul (ho.apply Q)
  obtain ⟨V,hV⟩ := hv.polynomial hl (fun a ha => by
    obtain ⟨b,hb,_⟩ := hr a ha
    exact ⟨b,hb⟩)
  apply no_simple_poles hk ho hd.ge hU hV
  intro a ha
  obtain ⟨b,hb,hn,hh⟩ := hr a ha
  exact ⟨(hb.read hV).trans_ne hn,hh⟩

theorem exclude [IsAlgClosed K] [CharZero K] {q : Polynomial K} (hk : Keller P Q)
    (ht : t ≠ 0) (hc : Contact p e n z P Q)
    (hw : Contact p e n w (translateX t P) (translateX t Q))
    (hp : Bound (dir 1 1) P m)
    (hj : Light.Deep (d+2) m (translateY q (atInfinity m P))) (hq : q.natDegree ≤ d+1)
    (hl : d+2 ≤ p*2) : False := by
  let L := X*(X-C t)
  have hn : L ≠ 0 := mul_ne_zero X_ne_zero (X_sub_C_ne_zero _)
  have hd : d+2 ≤ (L^p).natDegree := by
    rw [natDegree_pow,natDegree_mul X_ne_zero (X_sub_C_ne_zero _),natDegree_X,natDegree_X_sub_C]
    exact hl
  obtain ⟨R,h₀,h₁,hb⟩ := interpolate ht (z*(-t)^p) (w*t^p)
    (pow_ne_zero p hn) hd hq hp hj
  apply two_points hk ht (f := poly K R / poly K (L^p)) (by rw [map_pow]; exact Over.div hn R p) hb
  · have hc' : Contact p e n z (translateX 0 P) (translateX 0 Q) := by
      simpa only [translateX,map_zero,add_zero,subst_id]
    refine hc'.values (H := (X-C t)^p) ?_ (by simp [ht]) (by simpa using h₀)
    rw [map_zero,sub_zero,mul_pow]
  refine hw.values (H := X^p) ?_ (by simp [ht]) (by simpa using h₁)
  rw [mul_pow,mul_comm]

end J2.Section
