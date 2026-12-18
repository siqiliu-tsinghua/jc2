module

public import J2.Seven360.Cubic.Base
public import J2.RatioMoment.Affine
public import J2.Poles.Rescale
public import J2.Poles.SharpBox
public import J2.Residue.Two

/-! # Normalizing the two sevenfold points without a degree bound -/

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


open MomentOrder

structure Twins (P Q : Plane K) (f : K[X]) (J : K) (n : ℕ) : Prop extends
    Face 3 5 3 2 n P Q f J where
  leftRoot : f.rootMultiplicity 0 = 7
  rightRoot : f.rootMultiplicity 1 = 7
  simple : ∀ x, x ≠ 0 → x ≠ 1 → f.rootMultiplicity x ≤ 1

omit [CharZero K] [IsAlgClosed K] in
theorem low_affine (h : Face 3 5 3 2 n P Q f J) (hn : 0 < n)
    (p : Low P Q n d) (z : K) (hw : w ≠ 0) :
    Low (dilate 1 w (w^(3*n))⁻¹ (center z P)) (dilate 1 w (w^(5*n))⁻¹ (center z Q)) n d := by
  intro i hi
  have hs (g : K[X]) (hg : g.natDegree ≤ d) : AtIndex (Q^1) (vertical g*P^2) (5*n) 300 4 0 := by
    have ht (l : ℕ) (hl : l < d+1) : Probe Q (y K^l*P^2) (border Q) (5*n) 300 4 0 := by
      obtain ⟨B,R,hB,he⟩ := p l (by omega)
      exact ⟨B,R,hB,hB.border_of_degree (by decide) (by rw [h.second]; exact h.monic.pow _)
        (by rw [h.second,natDegree_pow,h.degree]) one_ne_zero (by simp),he⟩
    obtain ⟨B,R,hB,_,he⟩ := Probe.zero_poly ht (g := g) (by omega)
    rw [pow_one]
    exact ⟨B,R,hB,he⟩
  have hx := RatioMoment.affine (by omega) hs (f := X^i) (by rw [natDegree_X_pow]; exact hi)
    z hw (inv_ne_zero (pow_ne_zero (5*n) hw)) (w^(3*n))⁻¹
  rwa [pow_one,map_pow,vertical_X] at hx

theorem witness (h : Face 3 5 3 2 n P Q f J) (hn : n ≤ 18) (hr : f.rootMultiplicity z = 7)
    (hs : Simple f) (low : Low P Q n d) (hd : 2 ≤ d) :
    ∃ (U V : Plane K) (F : K[X]) (j : K), Twins U V F j n ∧ Low U V n d ∧
      (AtIndex P Q (3*n) 300 6 0 → AtIndex U V (3*n) 300 6 0) ∧
      (Moment.Box P 9 (3*n) → Moment.Box U 9 (3*n)) ∧
      (Moment.Box Q 15 (5*n) → Moment.Box V 15 (5*n)) := by
  have hn' : 0 < n := by have := order_le_degree f z; rw [h.degree,hr] at this; omega
  by_cases he : ∀ t, t ≠ z → f.rootMultiplicity t ≤ 1
  · exact (SevenGap.Isolated.exclude ⟨h,hr,he⟩ hn'
      (fun j hj => low j (by omega))).elim
  push Not at he
  obtain ⟨t,ht,hl⟩ := he
  have ht' := (hs t).resolve_left (by omega)
  have hw := sub_ne_zero.mpr ht
  have hu := h.translate z
  obtain ⟨j,hg⟩ := hu.rescale hw
  have ho (y : K) : (scaled (t-z) n (f.comp (X+C z))).rootMultiplicity y =
      f.rootMultiplicity ((t-z)*y+z) := by
    rw [scaled_order_at hw hu.monic.ne_zero,order_comp h.monic.ne_zero (by simp),eval_add,eval_X,eval_C]
  refine ⟨_,_,_,_,⟨hg,by rw [ho,mul_zero,zero_add,hr],by rw [ho,mul_one,sub_add_cancel,ht'],?_⟩,
    low_affine h hn' low z hw,?_,?_,?_⟩
  · intro y hy hy'
    rw [ho]
    have h₀ : (t-z)*y+z ≠ z := by simp [hw,hy]
    have h₁ : (t-z)*y+z ≠ t := by
      rw [Ne,← eq_sub_iff_add_eq]
      exact fun he => hy' (mul_left_cancel₀ hw (he.trans (mul_one _).symm))
    have hh := three_orders h.monic.ne_zero ht h₁.symm h₀.symm
    rw [h.degree,hr,ht'] at hh
    exact (hs _).resolve_right (by omega)
  · rintro ⟨B,R,g,hR⟩
    refine ⟨_,_,(g.shift z).scale 1 hw (inv_ne_zero (pow_ne_zero _ hw)) _,?_⟩
    rw [entry_dilate,shift_entry g.low (by omega),hR,mul_zero]
  · intro hp
    exact ⟨(hp.centered z).left.dilate _ _ _,(hp.centered z).right.dilate _ _ _⟩
  intro hq
  exact ⟨(hq.centered z).left.dilate _ _ _,(hq.centered z).right.dilate _ _ _⟩

end Cubic

end J2.Seven360
