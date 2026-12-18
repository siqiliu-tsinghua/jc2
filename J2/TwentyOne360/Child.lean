module

public import J2.TwentyOne360.Angle
public import J2.TwentyOne360.Parent
public import J2.RatioMoment.Separate
public import J2.RatioMoment.Heavy
public import J2.Poles.Forced

/-! # Separating the two local moments of three sevenfold roots -/

@[expose] public section
noncomputable section
namespace J2.TwentyOne360
open Polynomial Residue Poles
open scoped Classical

open MomentOrder RatioMoment Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H R : Plane K} {f : K[X]} {z J v : K} {i j w d : ℕ}

structure Block (P Q : Plane K) (f : K[X]) (J z : K) : Prop extends
    Face 3 4 12 4 21 P Q f J where
  root : f.rootMultiplicity z = 7
  masses : ∀ t, 0 < f.rootMultiplicity t → f.rootMultiplicity t = 7

namespace Block

variable (h : Block P Q f J z)
include h

omit [CharZero K] [IsAlgClosed K] in
private theorem base_monic : (border P).Monic := by rw [h.first]; exact h.toFace.monic.pow _

omit [CharZero K] [IsAlgClosed K] in
private theorem size : (border P).natDegree = 63 := by rw [h.first,natDegree_pow,h.degree]

omit [CharZero K] in
private theorem prior {x : K} (hx : f.rootMultiplicity x = 7)
    (prev : ∀ j < i, Quiet P Q 256 j) : Before (center x P^1) (center x Q) 21 256 i := by
  rw [pow_one]
  exact before prev (by decide) h.base_monic h.size (by decide) (by decide)
    (by rw [h.first,order_pow h.toFace.monic.ne_zero,hx])

private theorem step (hi : i ≤ 15) (hw : w ≤ 2) (ht : 3*i < 40+5*w)
    (prev : ∀ j < i, Quiet P Q 256 j)
    (tests : ∀ d < 3*w, AtIndex P (y K^d*Q) 63 256 i 0) : Quiet P Q 256 i := by
  have hc : (group f 7).card ≤ 3 := by
    have := group_bound f 7
    rw [h.degree] at this
    omega
  refine separate_group (by decide) (by omega) h.first h.toFace.monic h.size hc (w := w) ?_ tests
  intro x hx q v hq hv
  have he := h.masses x hx
  rw [he] at hv
  obtain ⟨_,_,path,_,t⟩ := (h.chart he (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 5 3) rfl
  have hv' := (h.prior he prev).move (by decide) path
    (G := y K^q) (v := v) (by rwa [pow_one])
  exact delayed t (p := 1) (q := 1) (N := 256) (i := i) (by decide)
    (hq he) (by omega) (by omega) (by simpa only [pow_one] using hv')

theorem below : Below P Q := by
  refine ⟨h.base_monic,h.size,?_⟩
  intro i hi tests
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have prev (j : ℕ) (hj : j < i) : Quiet P Q 256 j := ih j hj (by omega) (by intros; omega)
    by_cases he : i = 14
    · exact h.step (w := 1) (by omega) (by decide) (by omega) prev (by rw [he]; exact tests he)
    exact h.step (w := 0) (by omega) (by decide) (by omega) prev (by intros; omega)

theorem impossible (g : Outer U V P Q) : False := by
  have prev (j : ℕ) (hj : j < 15) : Quiet P Q 256 j := by
    refine h.below.quiet j (by omega) ?_
    intro _ k hk
    apply g.step.earlier (N := 256) (i := 24)
    · intro i hi
      simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using
        (g.quiet h.below (by omega : i ≤ 23)).at_order g.window.monic g.root (by decide) k
    all_goals omega
  have hq := h.step (w := 2) (by decide : 15 ≤ 15) (by decide) (by decide) prev
    (fun d hd => g.tests h.below hd)
  have ho : (border P).rootMultiplicity z = 21 := by
    rw [h.first,order_pow h.toFace.monic.ne_zero,h.root]
  have hv := hq.at_order h.base_monic ho (by decide) 1
  obtain ⟨_,_,path,g',t⟩ := (h.chart h.root (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 5 3) rfl
  have hu := (h.prior h.root prev).move (by decide) path
    (G := y K^1) (v := 0) (by rwa [pow_one])
  obtain ⟨G,hG,_⟩ := order_factor h.toFace.monic.ne_zero z
  rw [h.root] at hG
  have ht := t.endForm g' path h.first h.second (h.centered z) hG (d := 1) rfl (by decide) rfl
  obtain ⟨T,hd,h₀,hdiv⟩ := hu.weighted_power_leading (p := 1) (m := 3*7)
    (by decide) t.ap t.bp t.first t.second (y_lead K 5 3 1) rfl (by decide) ht.da
  exact Certificate.pole ht (by norm_num [h.jn]) hd (h₀.trans (zero_mul _)) (by simpa using hdiv)

end Block

end J2.TwentyOne360
