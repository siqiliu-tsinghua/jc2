module

public import J2.Seven360.Cubic.Quartic
public import J2.Seven360.Cubic.Low
public import J2.Residue.ChildDelay

/-! # The sharp ordinary residue and a rectangular contradiction -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Cubic

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}

variable {v c γ u o : ℕ} {G : Plane K}


theorem throughFive (h : Face 3 5 3 2 18 P Q f J) (hs : Simple f) (g : Piece P Q T R 54 300) :
    X^6 ∣ slice R 53 := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [slice_coeff]
  by_contra hn
  obtain ⟨t,k,U,W,hk,_,ht,hu,he,hw⟩ := g.pole (by decide) (by omega : i < 300) hn
  rw [h.first,order_pow h.monic.ne_zero] at ht
  rcases hs t with hz|hz
  · have := hu.weight hk he (by omega) hw (h.source.centered t) (by omega)
    rw [show k = 3 by omega] at this
    omega
  rw [hz] at ht
  subst k
  have hd := (h.chart hz (by decide)).delay (by decide +kernel) (by decide : Nat.Coprime 2 5)
    rfl (i := i) (by omega) (N := 300) (by decide) (1:Plane K)
  rw [one_mul] at hd
  exact hw (hd _ ⟨U,W,hu,he,rfl⟩)

theorem sharp (h : Face 3 5 3 2 18 U V f J) (hs : Simple f) (hr : f.rootMultiplicity z = 7)
    (hl : Low U V 18 4) (g : Piece U V T W 54 300) (hx : Expansion A B (slice W 53) 9 300)
    (hb : B ≠ 0) : A ≠ 0 ∧ B.rootMultiplicity 0 ≤ A.rootMultiplicity 0+3 := by
  have hn : (slice W 53).coeff 6 ≠ 0 := by
    intro he
    obtain ⟨_,_,_,_,u,v,w,_⟩ := witness h (by decide) hr hs hl (by decide)
    obtain ⟨_,_,r⟩ := u.clear (by decide)
    exact u.contradiction r (.inl ⟨w ⟨T,W,g,by rw [← slice_coeff];exact he⟩,v⟩)
  obtain ⟨ha,he⟩ := hx.order hb (by decide : 6 < 300) (throughFive h hs g) hn
  exact ⟨ha,by omega⟩

theorem boxed (h : Face 3 5 3 2 18 P Q f J) (hs : Simple f) (hr : f.rootMultiplicity z = 7)
    (hp : Moment.Box P 9 54) (hq : Moment.Box Q 15 90)
    (ha : Face 3 5 3 2 18 U V f a) (hl : Low U V 18 4) : False := by
  by_cases he : ∀ t, t ≠ z → f.rootMultiplicity t ≤ 1
  · exact SevenGap.Isolated.exclude ⟨ha,hr,he⟩ (by decide) (fun j hj => hl j (by omega))
  push Not at he
  obtain ⟨t,ht,hu⟩ := he
  have ht' := (hs t).resolve_left (by omega)
  have hw := sub_ne_zero.mpr ht
  have hj := h.translate z
  obtain ⟨j,hg⟩ := hj.rescale hw
  have ho (y : K) : (scaled (t-z) 18 (f.comp (X+C z))).rootMultiplicity y =
      f.rootMultiplicity ((t-z)*y+z) := by
    rw [scaled_order_at hw hj.monic.ne_zero,order_comp h.monic.ne_zero (by simp),eval_add,eval_X,eval_C]
  refine Twins.boxed ⟨hg,by rw [ho,mul_zero,zero_add,hr],by rw [ho,mul_one,sub_add_cancel,ht'],?_⟩
    ⟨(hp.centered z).left.dilate _ _ _,(hp.centered z).right.dilate _ _ _⟩
    ⟨(hq.centered z).left.dilate _ _ _,(hq.centered z).right.dilate _ _ _⟩
  intro y hy hy'
  rw [ho]
  have h₀ : (t-z)*y+z ≠ z := by simp [hw,hy]
  have h₁ : (t-z)*y+z ≠ t := by
    rw [Ne,← eq_sub_iff_add_eq]
    exact fun he => hy' (mul_left_cancel₀ hw (he.trans (mul_one _).symm))
  have hh := three_orders h.monic.ne_zero ht h₁.symm h₀.symm
  rw [h.degree,hr,ht'] at hh
  exact (hs _).resolve_right (by omega)

end Cubic

end J2.Seven360
