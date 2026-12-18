module

public import J2.Six352.Parent
public import J2.RatioMoment.Translation
public import J2.GD.LinearResidue

/-! # The first weighted test at the fourfold child -/

@[expose] public section
noncomputable section
namespace J2.Six352
open Polynomial Residue Poles MomentOrder Cluster RatioMoment
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V R H : Plane K} {z J : K} {f : K[X]} {i w : ℕ}

structure Block (P Q : Plane K) (f : K[X]) (J : K) : Prop extends
    Face 3 11 10 5 6 P Q f J where
  root : f.rootMultiplicity 0 = 4
  light : ∀ t, t ≠ 0 → f.rootMultiplicity t ≤ 1

namespace Block

variable (h : Block P Q f J)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem power : border (P^2) = f^6 := by rw [map_pow,h.first,← pow_mul]

omit [CharZero K] [IsAlgClosed K] in
theorem monic_power : (border (P^2)).Monic := by rw [h.power]; exact h.monic.pow _

omit [CharZero K] [IsAlgClosed K] in
theorem size : (border (P^2)).natDegree = 36 := by rw [h.power,natDegree_pow,h.degree]

omit [CharZero K] in
private theorem prior (prev : ∀ j < i, Quiet (P^2) Q 256 j) :
    Before (center 0 P^2) (center 0 Q) 24 256 i := by
  have ho : (border (P^2)).rootMultiplicity 0 = 24 := by rw [h.power,order_pow h.monic.ne_zero,h.root]
  rw [← map_pow]
  exact before prev (by decide) h.monic_power h.size (by decide) (by decide) ho

private theorem step (hi : i ≤ 54) (hw : w ≤ 2) (ht : 11*i < 567+27*w)
    (prev : ∀ j < i, Quiet (P^2) Q 256 j)
    (tests : ∀ d < w, AtIndex (P^2) (y K^d*Q) 36 256 i 0) : Quiet (P^2) Q 256 i := by
  have hc : (group f 4).card ≤ 1 := by
    have := group_bound f 4
    rw [h.degree] at this
    omega
  refine separate_group (by decide) (by omega) h.power h.monic h.size hc
    (w := w) ?_ (by simpa using tests)
  intro t hp q v hq hv
  by_cases hz : t = 0
  · subst t
    rw [h.root] at hv
    obtain ⟨_,_,path,_,u⟩ := (h.chart h.root (by decide)).forced
      (by decide +kernel) (by decide : Nat.Coprime 27 11) rfl
    rw [map_pow] at hv
    have hu := (h.prior prev).move (by decide) path hv
    exact delayed u (p := 2) (q := 1) (N := 256) (i := i) (by decide) (hq h.root)
      (by omega) (by omega) (by rwa [pow_one])
  have hs := (h.source.power 1).denominator (by decide : 0 < 2)
  rw [pow_one,mul_one] at hs
  have := h.light t hz
  exact ratio_light (hs.centered t) (by omega) (l := 6) (by decide)
    (by omega) (by omega) (by omega) hv

theorem child : Child (P^2) Q := by
  refine ⟨h.monic_power,h.size,?_⟩
  intro i hi tests
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have prev (j : ℕ) (hj : j < i) : Quiet (P^2) Q 256 j :=
      ih j hj (by omega) (fun hl k hk => tests (by omega) k (by omega))
    by_cases hs : i < 52
    · exact h.step (w := 0) (by omega) (by decide) (by omega) prev (by intros; omega)
    apply h.step (w := 1) (by omega) (by decide) (by omega) prev
    intro d hd
    exact (show d = 0 by omega).symm ▸ tests (by omega) i le_rfl

theorem impossible (g : Parent U V (P^2) Q) : False := by
  have prev (j : ℕ) (hj : j < 54) : Quiet (P^2) Q 256 j :=
    h.child.vanish j (by omega) (fun _ _ _ => g.tests h.child (by omega) (by decide))
  have hv := h.step (w := 2) (by decide : 54 ≤ 54) (by decide) (by decide)
    prev (fun _ hd => g.tests h.child le_rfl (by omega))
  have ho : (border (P^2)).rootMultiplicity 0 = 24 := by rw [h.power,order_pow h.monic.ne_zero,h.root]
  have hu := hv.at_order h.monic_power ho (by decide) 1
  rw [map_pow] at hu
  obtain ⟨_,_,path,g',t⟩ := (h.chart h.root (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 27 11) rfl
  have ht := (h.prior prev).move (by decide) path hu
  obtain ⟨G,hG,_⟩ := order_factor h.monic.ne_zero 0
  rw [h.root] at hG
  have u := t.endForm g' path h.first h.second (h.centered 0) hG (d := 2) rfl (by decide) rfl
  obtain ⟨T,hd,h₀,hdiv⟩ := ht.weighted_power_leading (p := 2) (m := 3*4)
    (by decide) t.ap t.bp t.first t.second (y_lead K 27 11 1) rfl (by decide) u.da
  exact GD.linear_residue (q := 5) (d := 2) (w := 1) (p := 1) (j := 2) (e := 5)
    u.da u.db u.first u.second u.eqn (by norm_num [h.jn]) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) rfl hd (by simpa only [pow_one] using hdiv)
    (h₀.trans (zero_mul _))

end Block

end J2.Six352
