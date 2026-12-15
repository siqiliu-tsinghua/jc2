module

public import J2.TwoTwentyEight.Pair
public import J2.Poles.Rescale
public import J2.Cover.Orbit
public import J2.Path.Crossing

/-! # Normalizing the two sevenfold roots at (152,228) -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
    {f g : Polynomial K} {J z : K}

structure Twin (P Q R : Plane K) (f : Polynomial K) (J : K) : Prop extends
    Poles.Data 2 3 4 3 16 5 P Q R f J where
  leftRoot : f.rootMultiplicity 0 = 7
  rightRoot : f.rootMultiplicity 1 = 7
  simple : ∀ t : K, t ≠ 0 → t ≠ 1 → f.rootMultiplicity t ≤ 1

namespace Twin

theorem masses {n : ℕ} (h : Branch P Q H z n 2 3 60 16 4 1 4 3 7) :
    (GD.unitLeading (col H)).rootMultiplicity (z^4) = 7 ∧
    ∀ t : K, (GD.unitLeading (col H)).rootMultiplicity t ≤ 1 ∨
      (GD.unitLeading (col H)).rootMultiplicity t = 7 := by
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hh := h.column_positions ho
  have hc : ((Sieve.Edge.mk 60 16 4 1 4 3 7).corners 2 3).all (fun t =>
      t.2.all fun i => decide (i ≤ 1 ∨ i = 7)) = true := by decide +kernel
  have hp := List.all_eq_true.mp hc _ (h.corners ho hz)
  refine ⟨by rw [hh.order (pow_ne_zero 4 h.root_ne),pow_one,hz],?_⟩
  intro t
  by_cases he : t = 0
  · subst t
    have hn := (Cover.positive_zero h).2
    omega
  rw [hh.order he,pow_one]
  by_cases hl : L.rootMultiplicity t ≤ 1
  · exact Or.inl hl
  have hm := (Opposite.masses_mem L).mpr ⟨t,(GD.root_mem hh.ne).mpr (by omega),rfl⟩
  exact of_decide_eq_true (List.all_eq_true.mp hp _ hm)

omit [CharZero K] [IsAlgClosed K] in
theorem simple_rest {b : K} (hf : f ≠ 0) (hd : f.natDegree = 16)
    (h₀ : f.rootMultiplicity 0 = 7) (hb : b ≠ 0) (h₁ : f.rootMultiplicity b = 7)
    (hs : ∀ t : K, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 7) :
    ∀ t : K, t ≠ 0 → t ≠ 1 → (scaled b 16 f).rootMultiplicity t ≤ 1 := by
  intro t ht hu
  rw [scaled_order_at hb hf]
  obtain ⟨g,hg,hn⟩ := order_factor hf 0
  rw [h₀,map_zero,sub_zero] at hg
  have hg' : g ≠ 0 := by intro he; exact hn (by simp [he])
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

private theorem normalize (d : Poles.Data 2 3 4 3 16 5 P Q R f J)
    (h₀ : f.rootMultiplicity 0 = 7)
    (hs : ∀ t : K, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 7) :
    ∃ U V W : Plane K, ∃ F : Polynomial K, ∃ j : K, Twin U V W F j := by
  by_cases hl : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 1
  · exact (Single.impossible ⟨d,h₀,hl⟩).elim
  push Not at hl
  obtain ⟨b,hb,hm⟩ := hl
  have h₁ := (hs b).resolve_left (by omega)
  obtain ⟨U,V,W,j,e⟩ := d.rescale hb (by decide) (by decide)
  refine ⟨_,_,_,_,_,e,by rw [scaled_order_at hb d.monic.ne_zero,mul_zero,h₀],
    by rw [scaled_order_at hb d.monic.ne_zero,mul_one,h₁],?_⟩
  exact simple_rest d.monic.ne_zero d.degree h₀ hb h₁ hs

theorem input (h : Branch P Q H z 76 2 3 60 16 4 1 4 3 7) :
    ∃ U V W : Plane K, ∃ F : Polynomial K, ∃ j : K, Twin U V W F j := by
  obtain ⟨hz,hl⟩ := masses h
  obtain ⟨_,_,_,_,g,_,_⟩ := Cover.full h (γ := 5) rfl rfl
  apply normalize (g.translate (z^4))
  · rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),
      eval_add,eval_X,eval_C,zero_add,hz]
  intro t
  rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),
    eval_add,eval_X,eval_C]
  exact hl _

end Twin

end J2.TwoTwentyEight
