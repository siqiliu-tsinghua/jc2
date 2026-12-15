module

public import J2.ExtraSeven.Single
public import J2.Poles.GroupMoments
public import J2.Poles.TwoContributors

/-! # Reducing all mass lists to one or two normalized sevenfold points -/

@[expose] public section
noncomputable section
namespace J2.ExtraSeven
open Polynomial Residue Poles Moment DoubleSeven TwoTwentyEight

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q B H U V Z : Plane K} {f W G : K[X]} {J z b : K} {i j : ℕ}

def Roots (f : K[X]) := f.rootMultiplicity 0 = 7 ∧
  ∀ t : K, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 7

omit [CharZero K] [IsAlgClosed K] in
theorem classify (d : Face 2 3 4 3 20 P Q f J) (h : Roots f) :
    Single P Q f J ∨ ∃ b a : K, b ≠ 0 ∧ PairFace
      (dilate 1 b (b^40)⁻¹ P) (dilate 1 b (b^60)⁻¹ Q) (scaled b 20 f) a := by
  obtain ⟨h₀,hs⟩ := h
  by_cases hl : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 1
  · exact Or.inl ⟨d,h₀,hl⟩
  push Not at hl
  obtain ⟨b,hb,hm⟩ := hl
  have h₁ := (hs b).resolve_left (by omega)
  obtain ⟨a,e⟩ := d.rescale hb
  refine .inr ⟨b,a,hb,e,by rw [scaled_order_at hb d.monic.ne_zero,mul_zero,h₀],
    by rw [scaled_order_at hb d.monic.ne_zero,mul_one,h₁],?_⟩
  intro t ht hu
  rw [scaled_order_at hb d.monic.ne_zero]
  obtain ⟨g,hg,hn⟩ := order_factor d.monic.ne_zero 0
  rw [h₀,map_zero,sub_zero] at hg
  have hg' : g ≠ 0 := by intro he; exact hn (by simp [he])
  have hd := d.degree
  rw [hg,natDegree_mul (pow_ne_zero _ X_ne_zero) hg',natDegree_X_pow] at hd
  have ho : ∀ a : K, a ≠ 0 → f.rootMultiplicity a = g.rootMultiplicity a := by
    intro a ha
    rw [hg,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hg'),
      rootMultiplicity_eq_zero (by simp [IsRoot,ha]),zero_add]
  have ht' := ho _ (mul_ne_zero hb ht)
  have ha := Cover.two_orders hg' (show b*t ≠ b by simpa [hb] using hu)
  have hl := hs (b*t)
  rw [ho b hb] at h₁
  omega

theorem no_cap (h : Face 2 3 4 3 20 P Q f J) (hr : Roots f) (hp : Box P 8 40)
    (hq : Box Q 12 60) : False := by
  rcases classify h hr with s|⟨b,a,_,e⟩
  · exact s.no_cap hp hq
  exact no_pair_cap e ⟨hp.left.dilate _ _ _,hp.right.dilate _ _ _⟩
    ⟨hq.left.dilate _ _ _,hq.right.dilate _ _ _⟩

theorem signal (h : Face 2 3 4 3 20 P Q f J) (hr : Roots f) (hp : Bound (axis 1) P 40)
    (hq : Bound (axis 1) Q 60) (h₀ : AtIndex P Q 40 128 4 0)
    (h₁ : AtIndex P (y K^1*Q) 40 128 4 0) : False := by
  rcases classify h hr with s|⟨b,a,hb,e⟩
  · obtain ⟨_,_,_,hs⟩ := s.read hp hq
    exact hs h₀
  apply pair_signal e (hp.dilate _ _ _) (hq.dilate _ _ _)
  · obtain ⟨_,_,hw,hv⟩ := h₀
    exact ⟨_,_,hw.scale 1 hb (inv_ne_zero (pow_ne_zero _ hb)) _,by rw [entry_dilate,hv,mul_zero]⟩
  obtain ⟨_,_,hw,hv⟩ := h₁
  have he : dilate 1 b b⁻¹ (y K) = y K := by
    rw [dilate,subst_y,← mul_assoc,← map_mul,inv_mul_cancel₀ hb,map_one,one_mul]
  have ha := hw.scale 1 hb (inv_ne_zero (pow_ne_zero 40 hb)) (b⁻¹*(b^60)⁻¹)
  rw [pow_one,← scale_product rfl,he] at ha
  rw [pow_one]
  exact ⟨_,_,ha,by rw [entry_dilate,hv,mul_zero]⟩

open scoped Classical in
theorem early (h : Face 2 3 4 3 20 P Q f J) (hr : Roots f) (hi : i < 4)
    (hv : AtIndex P Q 40 128 i z) : z = 0 := by
  obtain ⟨w,he,hw⟩ := hv.root_sum (c := 1) (r := 2) (m := 20)
    (by rw [map_one,one_mul,h.first]) one_ne_zero h.monic h.degree
    (by decide) (by decide) (by omega)
  rw [← he]
  refine Finset.sum_eq_zero fun t hm => ?_
  have ht := (GD.root_mem h.monic.ne_zero).mp hm
  have hh := hw t ((rootMultiplicity_pos h.monic.ne_zero).mp ht)
  rcases hr.2 t with hs|hs
  · exact h.light_through ht hs (by decide) (n := 4) (by decide) (by decide) hi.le hh
  rw [hs,← one_mul Q] at hh
  exact weight_early (h.chart hs (by decide)) (a := 1) (b := 2)
    (by decide +kernel) (by decide) rfl (by omega) (by decide) hh

end J2.ExtraSeven
