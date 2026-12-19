module

public import J2.ThreeEightyNine.EightTwentyFour
import J2.Residue.SwitchedDelay

/-! # The unique large orbit and evaluation on the boundary of the moment support -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {p n : ℕ} {G : Plane K}

namespace Three

/-- All nonzero poles that can occur on the boundary have the same p-th power. -/
theorem orbit (g : Three P Q R T f J p n) :
    ∃ A ≠ (0:K), ∀ z : K, z ≠ 0 →
      66-6*p ≤ 3*(faceCol (dir p 1) 66 P).rootMultiplicity z → z^p = A := by
  have s := g.split
  obtain ⟨u,hu,hu'⟩ := s.large g.toBoard g.rows g.lead (by have := g.remaining; omega)
  have hx : 0 < dir p 1 0 := by simpa using s.pos
  have ht : Top (dir p 1) P 66 :=
    top_of_mem (by simpa [Level] using s.level) g.toBoard.orders.2.vertex (by simp [wt_idx])
  obtain ⟨W,hW⟩ := face_orbits s.pos ht
  have hd := s.level.faceCol_degree g.toBoard.orders.2.vertex hx (by simp)
  norm_num at hd
  have hm := hW.total
  rw [hd] at hm
  have ho := s.order
  have hw : W.natDegree = 6*n := by
    apply Nat.eq_of_mul_eq_mul_left s.pos
    rw [mul_left_comm p 6 n]
    omega
  refine ⟨u^p,pow_ne_zero _ hu,?_⟩
  intro z hz hz'
  by_contra hne
  rw [hW.order hu] at hu'
  rw [hW.order hz] at hz'
  have := Cover.two_orders hW.ne hne
  rcases g.cases with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩ <;> omega

private theorem point {U V B D : Plane K} {i E F k N : ℕ} {c : ℤ}
    (hs : Source U V E F c) (h : Piece U (G*V) B D k N)
    (hk : 0 < k) (he : border B = X^k) (hi : i+2*E < N)
    (ht : E+i = F+3) (hc : c*k ≤ E) (hl : 3*k ≤ E)
    (hg : (border G).eval 0 = 0) : entry D i (k-1) = 0 := by
  by_contra hn
  have hw := h.power_weight hk he hi hn (hs.multiple _) hc
  rw [show (E:ℤ)+i-F = 3 by omega] at hw
  have hb := h.power_sharp hk he hi hn (hs.multiple _) hc (by omega)
    (by rw [show (E:ℤ)+i-F = 3 by omega]; omega)
  have hv := h.factor_weight hk he hi hn hs hc (by decide : 0 < 1) (by decide : 0 < 1)
    (by omega) (by simpa using hb) (zoom_at_zero hg (le_refl 1) (le_refl 1))
  rw [show (E:ℤ)+i-F = 3 by omega] at hv
  omega

theorem edge_vanish (g : Three P Q R T f J p n) {B D : Plane K} {i N : ℕ}
    (h : Piece (reindex (dir p 1) 66 1 P) (G*zoom (p*4-1) p (invert 4 99 Q)) B D 66 N)
    (hi : i+2*(66-6*p) < N) (ht : 66-6*p+i = p*387+3)
    (h₀ : (border G).eval 0 = 0) (h₁ : x K^2 ∣ zoom 1 1 G)
    (hg : ∀ z : K, z ≠ 0 → 66-6*p ≤ 3*(faceCol (dir p 1) 66 P).rootMultiplicity z →
      (border G).eval z = 0) : entry D i 65 = 0 := by
  by_contra hn
  obtain ⟨z,k,U,V,hk,_,hz,hV,hU,hV'⟩ := h.pole (by decide) (by omega : i < N) hn
  have hb : Bound (dir p 1) P 66 := g.split.level
  rw [hb.border_reindex] at hz
  change (faceCol (dir p 1) 66 P).rootMultiplicity z = k at hz
  rw [map_mul] at hV
  have hs := g.exterior_source.centered z
  have hp := g.split.pos
  have hc : (1-2*(p:ℤ))*k ≤ ↑(66-6*p) :=
    (mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg _)).trans (by omega)
  have hw := hV.power_weight hk hU hi hV' (hs.multiple _) hc
  rw [show (↑(66-6*p):ℤ)+i-↑(p*387) = 3 by omega] at hw
  have he : (border (center z G)).eval 0 = 0 := by
    rw [border_center,eval_comp,eval_add,eval_X,eval_C,zero_add]
    by_cases h' : z = 0
    · rwa [h']
    exact hg z h' (by rw [hz]; omega)
  by_cases hle : 3*k ≤ 66-6*p
  · exact hV' (point hs hV hk hU hi ht hc hle he)
  by_cases h' : z = 0
  · subst z
    have ho : k+6*(p*n) = 66 := by rw [← hz]; exact g.split.order
    rcases g.cases with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩
    · obtain rfl : k = 30 := by omega
      simp only [center,map_zero,add_zero,subst_id] at hV
      have hv := hV.factor_weight (by decide) hU hi hV' g.exterior_source hc
        (by decide : 0 < 1) (by decide : 0 < 1) (by decide)
        (by simpa using g.inward_zero ho) h₁
      omega
    all_goals omega
  have hmax : k ≤ 6*n := by rw [← hz]; exact g.split.cap g.toBoard h'
  have hd : 6 ∣ k := by
    have hp' := g.split.limit
    have htop : Top (dir p 1) P 66 :=
      top_of_mem hb g.toBoard.orders.2.vertex (by simp [wt_idx])
    rw [← hz]
    exact g.toBoard.orders.2.orders (by simp) (by simp; omega) (by simp; omega) htop z
  rcases g.cases with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩
  · omega
  · obtain rfl : k = 24 := by omega
    obtain ⟨V,d,hd,hj⟩ := g.outer_pair z
    exact hV' (twenty_four hd hj hs hV hU hi ht he)
  omega

end Three

end J2.ThreeEightyNine.Eights
