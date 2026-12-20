module

public import J2.FourHundred.FifteenThreeFourthCancel

/-! # The surviving eleventh moment at a fourth-root split -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

namespace Fourth

omit [CharZero K] [IsAlgClosed K] in
theorem border_zoom (G : Plane K) : border (zoom 5 4 G) = C ((border G).eval 0) := by
  obtain ⟨W,hW⟩ := zoom_at_zero (G := G-MvPolynomial.C ((border G).eval 0)) (by simp)
    (by decide : 1 ≤ 5) (by decide : 1 ≤ 4)
  have ht := congrArg border hW
  rw [map_sub,zoom,subst_C,map_sub,border_C,map_mul,pow_one,border_x,zero_mul] at ht
  exact sub_eq_zero.mp ht

theorem orbit_root (h : Fourth P Q U V f L) :
    ∃ a : K, a ≠ 0 ∧ ∀ t : K, f.IsRoot t → t ≠ 0 → t^4 = a := by
  obtain ⟨a,ha,he⟩ := (Opposite.masses_mem L).mp (by simp [h.masses] : 2 ∈ Opposite.masses L)
  have hn : a ≠ 0 := by
    rintro rfl
    exact h.orbit.nz ((mem_roots h.orbit.ne).mp (Multiset.mem_toFinset.mp ha))
  refine ⟨a,hn,fun t ht ht' => ?_⟩
  by_contra e
  have hd := Cover.two_orders h.orbit.ne e
  rw [← h.orbit.order ht',h.order ht ht',he,← Opposite.masses_total,h.masses] at hd
  contradiction

theorem compare (h : Fourth P Q U V f L) (ht : f.IsRoot t) (hn : t ≠ 0)
    (hg : border G = C a) (he : t^4 = b)
    (h₇ : Value (center t (innerQ V)) (center t (y K^7*(innerP U)^2)) 10 128 9 v)
    (h₁₁ : Value (center t (innerQ V)) (center t (y K^11*G*(innerP U)^2)) 10 128 9 w) :
    w = b*a*v := by
  have hc := h₁₁.add (h₇.pad (-(b*a)) 0)
  let Z := y K^11*G-MvPolynomial.C (b*a)*y K^7
  have hv : Value (center t (innerQ V)) (center t Z * (center t (innerP U))^2)
      10 128 9 (w-b*a*v) := by
    simpa [Z,center,sub_eq_add_neg,add_mul,mul_assoc] using hc
  apply sub_eq_zero.mp
  refine double_eval (h.sheet.chart t (h.order ht hn) (by decide)) hv (.inr ⟨rfl,?_⟩)
  rw [border_center,eval_comp]
  simp [Z,hg,← he]
  ring

theorem eleven (h : Fourth P Q U V f L)
    (hv : AtIndex (innerQ V) (y K^7*(innerP U)^2) 75 128 9 0)
    (hg : border G = C a) (ha : a ≠ 0)
    (hw : AtIndex (innerQ V) (y K^11*G*(innerP U)^2) 75 128 9 0) : False := by
  obtain ⟨b,hb,he⟩ := h.orbit_root
  obtain ⟨u,hu,hu'⟩ := h.sheet.sum (by decide) hv
  obtain ⟨w,hw,hw'⟩ := h.sheet.sum (by decide) hw
  have hf := h.sheet.monic.ne_zero
  have hz := (rootMultiplicity_pos hf).mp (by rw [h.orbit.order_zero]; decide)
  have hc := h.sheet.chart 0 h.orbit.order_zero (by decide)
  have hu₀ := hu' 0 hz
  have hw₀ := hw' 0 hz
  rw [h.orbit.order_zero] at hu₀ hw₀
  simp [center] at hc hu₀ hw₀
  have hn : u 0 ≠ 0 := fun e => tip_7 hc (e ▸ hu₀)
  have hwz : w 0 = 0 := by
    by_contra e
    have := tip_min hc hw₀ e (by decide)
    omega
  have hs : (∑ t ∈ f.roots.toFinset, (w t-b*a*u t)) = 0 := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,hu,hw,mul_zero,sub_zero]
  rw [Finset.sum_eq_single_of_mem 0 ((GD.root_mem hf).mpr
      (by rw [h.orbit.order_zero]; decide))] at hs
  · rw [hwz,zero_sub,neg_eq_zero] at hs
    exact mul_ne_zero (mul_ne_zero hb ha) hn hs
  intro t ht ht'
  have hr := (rootMultiplicity_pos hf).mp ((GD.root_mem hf).mp ht)
  have hv' := hu' t hr
  have hw' := hw' t hr
  rw [h.order hr ht'] at hv' hw'
  exact sub_eq_zero.mpr (h.compare hr ht' hg (he t hr ht') hv' hw')

theorem signal (h : Fourth P Q U V f L)
    (hv : Value V (y K^7*U^2) 75 512 31 0)
    (hg : (border G).eval 0 ≠ 0)
    (hw : Value V (y K^11*G*U^2) 75 512 36 0) : False := by
  have he := h.expand 11 (l:=0) (G:=G) (H:=zoom 5 4 G) (by simp)
  exact h.eleven (h.balance hv) (border_zoom G) hg
    (hw.zoom_to (by decide) h.tie.ap h.tie.bp h.tie.second he rfl (by decide))

end Fourth

variable {M : ℕ → K[X]}

theorem Pair.eleven (h : Pair P Q f z J)
    (hm : Minors.Table Q (P^2) B 100 512 5 M)
    (hc : RationalMinors.Cap 100 300 4 20 512 5 M)
    (u : Fourth (center z P) (center z Q) U V g L) :
    ∃ α β : K[X], α.eval 0 = z ∧ β.eval 0 = 0 ∧
      ∀ G : Plane K, (border G).eval z ≠ 0 →
        ¬AtIndex Q ((moveY α^11*(moveY β^4*G))*P^2) 100 512 36 0 := by
  obtain ⟨α,ha,h₁,h₂⟩ := Axis.path_move u.path
  obtain ⟨β,hb,r⟩ := h.minor
  refine ⟨α,β,ha,hb,fun G hg hv => ?_⟩
  obtain ⟨w,v,he,hw,hv⟩ := h.split (by decide) hv
  have hwz : w = 0 := by
    by_contra e
    rw [mul_left_comm (moveY α^11)] at hw
    have := r.lower (by decide) hw e
    omega
  rw [hwz,zero_add] at he
  subst v
  have ht := move hv ha (by decide)
  have hy : translateY α (moveY α) = y K := by simp [translateY,moveY,subst_along]
  rw [h₁,h₂,map_mul,map_pow,hy] at ht
  refine u.signal (h.cancel_seven hm hc u) ?_ ht
  rw [translateY,border_subst,map_add,border_y,border_along,ha,eval_comp]
  simpa [moveY,border_along,hb] using mul_ne_zero (pow_ne_zero 4 h.nz) hg


end J2.FourHundred.FifteenThree
