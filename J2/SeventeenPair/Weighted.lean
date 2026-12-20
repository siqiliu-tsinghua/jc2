module

public import J2.SeventeenPair.Arcs
public import J2.SeventeenLink.Weighted

/-! # Exterior residues against the fitted cubic -/

@[expose] public section
noncomputable section
namespace J2.SeventeenPair
open Polynomial Residue Poles SeventeenLink

variable {K : Type*} [Field K] {P Q H L T R U V W A B : Plane K} {z a b c d e w u v r s p q t J : K}
    {f g S G F M N D Z Y : K[X]} {m n i j k l : ℕ}

def weight (a b c d : K) : Plane K := y K^3*cubic a b c d

def inner (a b c d : K) : Plane K := y K^3*(x K*vertical (symbol a b c d)-y K)

variable [CharZero K]

theorem Frame.roots (h : Frame U V P Q) (ht : t ≠ 0) (hk : 0 < (border U).rootMultiplicity t) :
    t = 1 ∨ t = -1 := by
  by_contra! hn
  obtain ⟨L,hL,hl⟩ := order_factor h.link.nonzero t
  have he : L ≠ 0 := fun he => hl (by rw [he,eval_zero])
  have hp := pow_ne_zero ((border U).rootMultiplicity t) (X_sub_C_ne_zero t)
  have ho {z : K} (hz : z ≠ t) : (border U).rootMultiplicity z = L.rootMultiplicity z := by
    rw [hL,rootMultiplicity_mul (mul_ne_zero hp he),
      rootMultiplicity_eq_zero (by simp [IsRoot,sub_ne_zero.mpr hz]),zero_add]
  have hd := congrArg natDegree hL
  rw [natDegree_mul hp he,natDegree_pow,natDegree_X_sub_C,mul_one,h.link.degree] at hd
  have hm := three_orders he (one_ne_zero (α := K)) (w := -1) (by norm_num) (by simp)
  rw [← ho ht.symm,← ho hn.1.symm,← ho hn.2.symm,h.pos,h.neg,h.link.order] at hm
  omega

theorem Frame.light (h : Frame U V P Q) (t : K) (ht : t ≠ 0) :
    (border U).rootMultiplicity t ≤ 12 := by
  by_cases hk : 0 < (border U).rootMultiplicity t
  · rcases h.roots ht hk with rfl | rfl
    · exact h.pos.le
    · exact h.neg.le
  omega

variable [IsAlgClosed K]

theorem Frame.weighted (h : Frame U V P Q) (s : Arcs U f g a b c d) :
    Value U (weight a b c d*V) 42 400 42 0 := by
  let W := weight a b c d
  have hv : Level (dir 1 1) (W*V) 105 :=
    ((((bound_y K _).pow 3).mul (cubic_bound _ _ _ _)).mul h.link.right).mono (by decide)
  obtain ⟨B,R,hr,he⟩ := above_level h.link.left hv h.link.nonzero h.link.degree (by decide)
    (by decide) (i := 42) (N := 400) (by decide)
  have hz := (hr.full_order (by decide) h.link.nonzero h.link.degree 0).trans h.link.order
  suffices Value (center 0 U) (center 0 (W*V)) 42 400 42 (entry R 42 65) by
    simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply,he] using this
  refine hr.select_local hz (by decide) (by decide) (by decide) ?_
  intro t k v ht₀ hk ho hh
  obtain ⟨p,hp,ht,hc,hk'⟩ : ∃ p : K[X], p.eval 0 = t ∧
      Bound (inward 16 3) (translateY p U) (-192) ∧
      Bound (inward 16 3) (translateY p (cubic a b c d)) (-12) ∧ k = 12 := by
    rcases h.roots ht₀ (by omega) with rfl | rfl
    · exact ⟨f,s.left,s.first,s.near,ho.symm.trans h.pos⟩
    · exact ⟨g,s.right,s.second,s.far,ho.symm.trans h.neg⟩
  subst hk'
  obtain ⟨A,S,hs,ha,rfl⟩ := FourClusters.recenter_value hh hk hp
  rw [map_mul] at hs
  have hg : x K^12 ∣ zoom 16 3 (translateY p W) := by
    unfold W weight
    rw [map_mul,map_mul]
    exact dvd_mul_of_dvd_right ⟨_,zoom_eq (a := 16) (b := 3) (m := 12) hc⟩ _
  by_contra hn
  have hl := hs.factor_weight hk ha (by decide) hn (translated h.link.source p)
    (by decide) (by decide : 0 < 16) (by decide : 0 < 3) (by decide) ht hg
  norm_num at hl

omit [CharZero K] [IsAlgClosed K] in
theorem Frame.numerator (h : Frame U V P Q) (a b c d : K) :
    zoom 1 1 (weight a b c d*V) = x K^67*ramify 2 (inner a b c d*Q) := by
  have hv : zoom 1 1 V = x K^63*ramify 2 Q := h.link.second
  unfold weight inner
  rw [map_mul,map_mul,map_pow,cubic_zoom,hv,
    show zoom 1 1 (y K) = x K*y K by simp [zoom]]
  simp only [map_mul,map_pow,ramify_y]
  ring

end J2.SeventeenPair
