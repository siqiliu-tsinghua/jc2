module

public import J2.Fourteen23.Reverse

/-! # Vanishing of the second determinant in degree twenty-two -/

@[expose] public section
noncomputable section
namespace J2.Fourteen23
open Polynomial Poles Residue ThreeSixes TwoRows

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H G : Plane K}
    {f : K[X]} {J z d : K} {i w n : ℕ}
variable {l : ℕ}

namespace Reverse

theorem guide (g : Reverse P Q R f J) (hz : f.rootMultiplicity z = 14) :
    Guides P 20 Q 30 30 := by
  have h := g.full
  have hf := pow_ne_zero 2 h.monic.ne_zero
  have hu : Tall P 20 4 (f^2) := by
    refine ⟨by decide,by decide,layer_border h.first hf _,not_full_of_order hf (z := z) ?_ ?_,?_⟩
    · rw [order_pow h.monic.ne_zero,hz]; decide
    · rw [order_pow h.monic.ne_zero,hz,natDegree_pow,h.degree]; decide
    rw [natDegree_pow,h.degree]; decide
  exact (hu.outer (layer_border h.second (pow_ne_zero _ h.monic.ne_zero) 30)
    h.jn (i := 46) (by decide) h.equation).1

omit [CharZero K] [IsAlgClosed K] in
theorem shift (g : Reverse P Q R f J) (ht : 0 < l) (hu : l ≤ 6) (a : K) :
    Reverse (subst (x K) (shiftY l a) P) (subst (x K) (shiftY l a) Q)
      (subst (x K) (shiftY l a) R) f J :=
  ⟨g.full.shear ht hu a,g.hit.shear (by decide) l a⟩

theorem diagonal (g : Reverse P Q R f J) (hl : 1 ≤ l) (hu : l ≤ 6)
    (hp : Level (dir 1 l) P 40) :
    ∃ U V W, Reverse U V W f J ∧ Level (dir 1 1) U 40 := by
  induction l,hl using Nat.le_induction generalizing P Q R with
  | base => exact ⟨_,_,_,g,by simpa using hp⟩
  | succ k hk ih =>
    obtain ⟨a,ha⟩ := g.orders.pure_four rfl g.full.equation g.full.jn (by decide)
      (by simp) (by rw [dir_zero,dir_one]; omega) hp
    obtain ⟨hf,hm⟩ := ha.translate hp (by simp) (n := k+1) (by simp)
    have hs := g.shift (by omega) hu a
    refine ih hs (by omega) (advance hf hm (by decide) (by simp) rfl (by simp) ?_)
    intro u t hu' ht h'
    apply hs.orders.pure_four rfl hs.full.equation hs.full.jn (by decide) _ _ h'
    · simp [blend]; omega
    simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
    have hk' : (1:ℤ) ≤ k := by omega
    nlinarith

theorem impossible (g : Reverse P Q R f J) (hp : Level (dir 1 1) P 40)
    (hz : f.rootMultiplicity z = 14) (hs : ∀ t, t ≠ z → f.rootMultiplicity t ≤ 2) : False := by
  let L := faceCol (dir 1 1) 40 P
  have hv := g.orders.vertex
  have hd : L.natDegree = 40 := by simpa [L] using hp.faceCol_degree hv (by decide) (by decide)
  have hb (a : K) : 20 ∣ L.rootMultiplicity a := by
    simpa [L] using g.blocks (r := 1) (s := 1) hp (by decide) (by decide) (by decide) a
  have ht (a : K) : Reverse (tilt a P) (tilt a Q) (tilt a R) f J :=
    g.shift (by decide) (by decide) a
  have hw (a : K) : Heavy (tilt a P) (tilt a Q) f J z := ⟨(ht a).full.toFace,hz,hs⟩
  rcases two_blocks (by decide : 0 < 20) hd hb with ⟨a,ha⟩|⟨a,b,hn,ha,hb'⟩
  · have hu := top_of_mem hp hv (by simp [wt_idx])
    have hy : PureRow (dir 1 1) P 40 a := full_multiplicity (hu.faceCol_ne (by decide))
      (hp.faceCol_degree hv (by decide) (by decide)) (by simpa [L] using ha)
    obtain ⟨hu,hm⟩ := hy.translate hp (n := 1) (by decide) (by decide)
    have h₁ := (ht a).orders.half rfl hu hm
    have hq : tilt a Q ≠ 0 := fun e => (g.full.monic.pow 3).ne_zero
      (by rw [← (ht a).full.second,e,map_zero])
    have h₂ := ((ht a).guide hz).double (E := 20) (F := 30) (by decide)
      (ht a).orders.vertex hq (p := 2) (by decide) le_rfl h₁
    exact (hw a).rim (ht a).full.table.monic (rim_same h₁) (rim_same h₂)
  have hp' := g.half_width hp ha
  have hp'' := g.half_width hp hb'
  have side (t : K) := ((ht t).guide hz).right (by decide) (by decide)
    (ht t).orders.vertex (by decide)
  exact (hw a).rim (ht a).full.table.monic (rim_distinct hn hp' hp'')
    (rim_distinct hn (side a hp' (ht a).full.table.monic.bound)
      (side b hp'' (ht b).full.table.monic.bound))

end Reverse

theorem zero (g : Full P Q R f J) (h : Heavy P Q f J z) : ¬ Hit P Q 40 22 := by
  intro he
  obtain ⟨U,V,W,t,hp⟩ := Reverse.diagonal ⟨g,he⟩ (l := 6) (by decide) le_rfl g.table.first
  exact t.impossible hp h.root h.other

end J2.Fourteen23
